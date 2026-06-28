module Denicek.App.Webnicek

open Denicek
open Denicek.Html
open Denicek.Doc
open Denicek.Demos

// --------------------------------------------------------------------------------------
// Application state
// --------------------------------------------------------------------------------------

// (1) Document and its history - state

type DisplayEdit = 
  { Edit : Edit
    Evaluated : bool }

type DocumentState = 
  { Initial : Node 
    DocumentEdits : Edit list
    EvaluatedEdits : Edit list
    DisplayEditIndex : int
    ForkedFrom : DocumentState option
    // The following are computed by 'updateDocument'
    DisplayEdits : DisplayEdit list
    FinalHash : int
    CurrentDocument : Node 
    FinalDocument : Node }

// (2) Edit history panel - state

type HistoryState = 
  { HighlightedSelector : Selectors option
    SelectedEdits : Set<int>
    FullList : bool
    Display : bool }

// (3) View and navigation - state

type LocationModifier = Before | After
type Cursor = int list * LocationModifier

type ViewState = 
  { CursorLocation : Cursor
    CursorSelector : Selectors
    ViewSourceSelector : Selectors option
    ProvenanceSelectors : Selectors list 
    GeneralizedStructuralSelector : Selectors }

// (4) Command toolbox - state

type SelectorKind = GeneralizedSelector | CurrentSelector

type CommandRecommendationResult = 
  | EditRecommendation of Edit list list
  | NestedRecommendation of CommandRecommendation list
  | CompleteCommand of string
  
and CommandRecommendation = 
  { Icon : string
    Label : ApplicationState -> DomNode
    SelectorKind : SelectorKind  option
    ReferenceBehaviour : ReferenceBehaviour option
    Parser : Parsec.Parser<CommandRecommendationResult> }

and CommandState =
  { AltMenuDisplay : bool
    Command : string 
    KnownRecommendations : CommandRecommendation list
    Recommendations : (CommandRecommendation * Parsec.Template) list
    SelectedRecommendation : int
    CopySource : Selectors option }

// (5) Demos - state

and DemoState = 
  { Demos : option<list<string * ApplicationState * list<string * Edit list>>>
    Data : Map<string, Node> }

// All the states grouped together

and ApplicationState = 
  { ViewState : ViewState  
    CommandState : CommandState
    DocumentState : DocumentState
    HistoryState : HistoryState 
    DemoState : DemoState }

// --------------------------------------------------------------------------------------
// Application events
// --------------------------------------------------------------------------------------

// (1) Document and its history - events

type DocumentEvent = 
  | UndoLastEdit
  | Evaluate of all:bool
  | Unevaluate
  | MergeEdits of Edit list
  | SetEditIndex of int
  | MoveEditIndex of int 
  | ForkHistory
  | MergeHistory

// (2) Edit history panel - events

type HistoryEvent = 
  | HighlightSelector of Selectors option
  | ToggleEdit of int * bool
  | ExtendSelection of int (* -1 or +1 *)
  | SelectAll 
  | SelectNone
  | ToggleEditHistory
  | ToggleFullList

// (3) View and navigation - events

type CursorMove = 
  Backward | Forward | Previous | Next

type ViewEvent = 
  | MoveCursor of CursorMove
  | ToggleViewSource
  | ToggleProvenanceHighlight

// (4) Command toolbox - events
type CopySource = CurrentNode | MarkedNode

type CommandEvent = 
  | CancelCommand
  | BackspaceCommand
  | TypeCommand of string
  | PreviousRecommendation
  | NextRecommendation
  | SetRecommendation of int
  | CopyNode of CopySource  
  | ToggleAltMenu of bool

// (5) Demos - events

type DemoEvent = 
  | LoadDemos of list<string * ApplicationState * list<string * Edit list>> * Map<string, Node>
  
// All the events grouped together
// (EnterCommand is here because entering a command affects global application 
// state in too complex ways - it updates document, view, history, etc.)

type ApplicationEvent =  
  | ViewEvent of ViewEvent
  | HistoryEvent of HistoryEvent
  | CommandEvent of CommandEvent
  | DocumentEvent of DocumentEvent
  | ResetState of ApplicationState
  | DemoEvent of DemoEvent
  | EnterCommand  

// --------------------------------------------------------------------------------------
// General purpose helpers
// --------------------------------------------------------------------------------------

let (+?) s1 (b, s2) = if b then (s1 + " " + s2) else s1

module Helpers = 
  let nextListIndex length = 
    string length + "." + hash(System.Guid.NewGuid()).ToString("x")

  let (|InteractionNode|_|) = function
    | Record("x-interaction", 
        OrdList.Find "interactions" (List("x-interaction-list", ops)) & 
        OrdList.Find "historyhash" (Primitive(String hash)) ) ->
          let ops = ops |> OrdList.toList |> List.sortBy (fst >> int) |> List.map snd
          let opsWithHashes = ops |> List.collect Represent.unrepresent |> List.map (fun (op, h) ->
            if h.IsNone then failwith "InteractionNode: Interaction nodes should have hashes!"
            else h.Value, op)
          Some(System.Convert.ToInt32(hash, 16), opsWithHashes)
    | _ -> None

  let getSavedInteractions doc = 
    match select [Field "saved-interactions"] doc with 
    | [ Record("x-saved-interactions", saved) ] ->
        saved |> OrdList.toList |> List.map (function 
          | k, InteractionNode(hist, ops) -> k, hist, ops
          | _ -> failwith "getSavedInteractions: Expected x-interaction" )
    | _ -> []


  let historyHashClickHandler state trigger hist = fun _ _ -> 
    match Merge.takeUntilHash hist (fun e -> e.Edit) state.DocumentState.DisplayEdits with 
    | Some eds -> trigger(DocumentEvent(SetEditIndex(eds.Length - 1)))
    | _ -> ()

  let renderHistoryHash state trigger hist =
    h?a [ "href" => "javascript:;"; "click" =!> historyHashClickHandler state trigger hist ]
      [ text (hist.ToString("x")) ]

  let renderReference state trigger (baseSel, ref) = 
    let absSel = resolveReference baseSel ref
    let selected = state.HistoryState.HighlightedSelector = Some absSel
    h?a [ 
      "href" => "javascript:;"
      "class" => "selector" +? (selected, "selsel")
      "mouseover" =!> fun _ _ -> trigger(HistoryEvent(HighlightSelector(Some absSel)))
      "mouseout" =!> fun _ _ -> trigger(HistoryEvent(HighlightSelector None))
    ] [ 
      yield text (Format.formatReference ref)
    ]

  let renderAbsoluteReference state trigger sel = 
    renderReference state trigger ([], (Absolute, sel))

  let getTargetSelectorPrefixes eds = 
    let sels = System.Collections.Generic.HashSet<_>()
    for ed in eds do
      let sel = Merge.getTargetSelector ed
      for prefix in List.prefixes sel do ignore(sels.Add(prefix))
    List.sort (List.ofSeq sels)

  let generalizeToStructuralSelector sels = 
    sels |> List.map (function Index _ -> All | s -> s)

  let replacePrefixInEdits prefix replacementSel edits = 
    let updateSel sel = 
      match removePrefix true false prefix sel with 
      | Some (_, rest) -> replacementSel @ rest
      | None -> sel
    edits |> List.map (fun op ->
      // First apply to all selectors (referenced), but then also to 
      // target selector which affects Append/AppendFrom operations
      let newSels = Merge.getSelectors op |> List.map updateSel
      let op = Merge.withSelectors newSels op
      Merge.withTargetSelector (updateSel (Merge.getTargetSelector op)) op )
  
  let makeUnique n = n + "." + hash(System.Guid.NewGuid()).ToString("x")

  let withUniqueGroupLabel prefix eds = 
    let lbl = makeUnique prefix 
    [ for ed in eds -> { ed with GroupLabel = lbl } ]

  let generalizeSaved t ops = 
    let newItems = ops |> List.choose (function
      | { Kind = ListAppend(s, n, _, _, _) } -> 
          Some(s @ [Index n], s @ [Index (makeUnique n)]) 
      | _ -> None)
    let ops = newItems |> List.fold (fun ops (osel, nsel) -> replacePrefixInEdits osel nsel ops) ops
    withUniqueGroupLabel t ops

  let applySavedInteraction t doc target prefix condOpt ops = 
    let check markerSel = 
      match condOpt with 
      | Some(condKind, condSel) ->
          let condSel = resolveReference markerSel (condKind, condSel)
          match select (condSel @ [Field "result"]) doc with [Primitive(String "true")] -> true | _ -> false
      | _ -> true
    [ for markerSel in expandWildcards target doc do
        if check markerSel then 
          yield replacePrefixInEdits prefix markerSel ops |> generalizeSaved t ]

// --------------------------------------------------------------------------------------
// Document and its history 
// --------------------------------------------------------------------------------------

module Document =
  open Denicek.Patterns

  let (++) s1 s2 = if s1 <> "" then s1 + "_" + s2 else s2
  
  let getTag nd = 
    match nd with 
    | List(tag, _) | Record(tag, _) -> tag
    | Primitive(Number _) -> "x-prim-num"
    | Primitive(String _) -> "x-prim-str"
    | Reference _ -> "x-reference"

  let isPlainTextNode = function
    | Reference _ | Primitive _ | Primitive _ -> true | _ -> false
  let isListNode = function List _ -> true | _ -> false
  let provenanceSel state path = 
    state.ViewState.ProvenanceSelectors |> List.exists (fun sel -> matches sel path)
  let generalizedSel state path = 
    matches state.ViewState.GeneralizedStructuralSelector path
  let cursorBefore state path =
    matches state.ViewState.CursorSelector path && snd state.ViewState.CursorLocation = Before 
  let cursorAfter state path =
    matches state.ViewState.CursorSelector path && snd state.ViewState.CursorLocation = After
  let highlightedSel state path =
    match state.HistoryState.HighlightedSelector with Some s -> matches s path | _ -> false
  let (|Select|) doc sel = select sel doc

  /// Render document as source code tree (browser dev-tools style)
  let renderSourceTree state trigger =  
    let rec loop path idAttrs nd = 
      h?div [
        "class" => 
          "treenode" 
          +? (isPlainTextNode nd, "inline") 
          +? (highlightedSel state path, "selsel")
          +? (cursorBefore state path, "cursor cursor-before")
          +? (cursorAfter state path, "cursor cursor-after")
          +? (generalizedSel state path, "gensel")
          +? (provenanceSel state path, "hiprov")
      ] [
        h?div ["class" => "treetag" ] [
          yield text "<"
          yield h?span [] [ text (getTag nd) ]
          for k, v in idAttrs do  
            yield text " "
            yield h?span [ "class" => "attrname" ] [ text k ]
            yield text "=\""
            yield h?span [ "class" => "attrvalue" ] [ text v ]
            yield text "\""
          yield text ">"
        ]
        h?div ["class" => "treebody" ] [
          match nd with
          | List(_, nds) -> 
              for i, a in nds do
                yield loop (path @ [Index i]) ["index", string i] a
          | Record(_, nds) -> 
              for f, a in nds do
                yield loop (path @ [Field f]) ["id", f] a
          | Reference(kind, sel) -> yield Helpers.renderReference state trigger (path, (kind, sel))
          | Primitive(String s) -> yield text s
          | Primitive(Number n) -> yield text (string n)              
        ]
        h?div ["class" => "treetag" ] [
          text "</"
          h?span [] [ text (getTag nd) ]
          text ">"
        ]
      ]
    loop

  /// Render node as document, potentially with embedded source code view somewhere
  let renderDocument state trigger =

    /// Event handlers specified as reference attributes and special "change" event for inputs
    let getEventHandlers nd tag path = [

      let makeHandler (id:string) histhash opsf = 
        id.Substring(1) =!> fun _ e ->
          let opss = opsf ()
          e.preventDefault()
          // TODO: Maybe this does the same thing as 'EditRecommendation' case in 'tryEnterCommand'?
          let baseeds = Merge.takeUntilHash histhash (fun x -> x) state.DocumentState.DocumentEdits 
          let baseeds = match baseeds with Some b -> b | _ -> failwith "getEventHandler: base history hash not found"
          for ops in opss do
            // Use unique ID to distinguish those edits from those occurring in the past
            // (without this, they will be treated as being the same and merged as no-op)
            let ops = ops |> Helpers.withUniqueGroupLabel id
            trigger(DocumentEvent(MergeEdits(baseeds @ ops)))
          trigger(DocumentEvent(Evaluate(true)))

      match nd with 
      | Record(_, nds) -> 
          for nd in nds do
            match nd with 
            | id, Record("x-handler", Lookup(
                Find "interactions" (Reference(_, Select state.DocumentState.CurrentDocument 
                  [Helpers.InteractionNode(histhash, ops) ])) &
                Find "target" (Reference(targetKind, targetSel)) &
                Find "condition" (Reference(condKind, condSel)) &
                Find "prefix" prefixNd )) when id.StartsWith "@" -> 
                let ops() = 
                  let targetSel = resolveReference path (targetKind, targetSel)
                  let condSel = resolveReference path (condKind, condSel)
                  let condSel = match removePrefix true false targetSel condSel with Some(_, condSel) -> condSel | _ -> failwith "getEventHandlers: target not prefix of condition"
                  let prefixSel = Represent.unrepresentSel prefixNd                  
                  Helpers.applySavedInteraction (id.Substring(0)) 
                    state.DocumentState.CurrentDocument targetSel prefixSel 
                      (Some(Relative, condSel)) (List.map snd ops)
                yield makeHandler id state.DocumentState.FinalHash ops // TODO: Use final hash here?
            | id, Reference(kind, Select state.DocumentState.CurrentDocument 
                    [Helpers.InteractionNode(histhash, ops) ]) when id.StartsWith "@" -> 
                yield makeHandler id histhash (fun () -> 
                  [ Helpers.generalizeSaved (id.Substring(1)) (List.map snd ops) ])
            | _ -> ()
      | _ -> ()

      if tag = "input" then 
        yield "change" =!> fun el _ ->
          let el = unbox<Browser.Types.HTMLInputElement> el
          let ed = 
            if el.``type`` = "checkbox" && el.``checked`` then
              RecordAdd(path, "@checked", None, None, Primitive(String "checked"))
            elif el.``type`` = "checkbox" && not el.``checked`` then
              RecordDelete(KeepReferences, path, "@checked")
            else
              RecordAdd(path, "@value", None, None, Primitive(String el.value))
          let edit = { Kind = ed; Dependencies = []; GroupLabel = "" }
          trigger(DocumentEvent(MergeEdits(state.DocumentState.DocumentEdits @ [ edit ])))
    ]

    /// Render source code or preview, depending on what's selected
    let rec loop informula path pid nd = 
      match state.ViewState.ViewSourceSelector with 
      | Some sel when matches path sel -> 
          h?div ["class" => "treedoc"] [ renderSourceTree state trigger path [] nd ]
      | _ -> 
          renderPreview informula path pid nd

    /// Render node in a what you see is what you get style
    and renderPreview informula path pid nd = 
      let tag = getTag nd

      let rcdattrs = 
        match nd with 
        | Record(_, nds) -> nds |> Seq.choose (function 
            | n, Primitive(String s) when n.StartsWith("@") -> Some(n.Substring(1) => s)
            | n, Primitive(Number m) when n.StartsWith("@") -> Some(n.Substring(1) => string m)
            | _ -> None)
        | _ -> []

      let attrs = [ 
        yield "id" => pid 
        yield "class" => 
          ""
          +? (highlightedSel state path, "selsel")
          +? (cursorBefore state path, "cursor cursor-before")
          +? (cursorAfter state path, "cursor cursor-after")
          +? (generalizedSel state path, "gensel")
          +? (provenanceSel state path, "hiprov")
        yield! getEventHandlers nd tag path
        yield! rcdattrs ]
      
      h?(tag) attrs [
        let binaryOps = dict ["plus","+"; "mul","*"; "minus","-"; "div","/"]
        let isBinaryOp = function 
          | Some(Reference(_, [Field "$builtins"; Field op ])) -> binaryOps.ContainsKey op 
          | _ -> false
        match nd with 
        | Record("x-formula", { Members = TryFind "left" l & TryFind "right" r & TryFind "op" op } ) 
              when l.IsSome || r.IsSome || isBinaryOp op ->
            let loop = loop true
            if not informula then yield text "="
            yield h?span ["class" => "formula"] [
              yield loop (path @ [Field "left"]) (pid ++ "left") (Option.defaultValue (ps "?") l)
              match op with 
              | None -> yield text " ∘ "
              | Some(Reference(_, [Field "$builtins"; Field op])) -> yield text $" {binaryOps.[op]} "
              | _ -> yield loop (path @ [Field "op"]) (pid ++ "op") (Option.defaultValue (ps " ? ") op)
              yield loop (path @ [Field "right"]) (pid ++ "right") (Option.defaultValue (ps "?") r)
            ]
        | Record("x-formula", nds) -> 
            let loop = loop true
            if not informula then yield text "="
            yield h?span ["class" => "formula"] [
              let op = nds |> Seq.tryFind (fun (f,_) -> f = "op") |> Option.map snd
              let args = nds |> Seq.filter (fun (f,_)-> f <> "op")
              match op with 
              | None -> yield text "@"
              | Some(Reference(_, [Field "$builtins"; Field op])) -> yield text op
              | Some(op) -> yield loop (path @ [Field "op"]) (pid ++ "op") op
              if Seq.length args > 0 then yield text "("
              for i, (f, a) in Seq.indexed args do
                if i <> 0 then yield text ", "
                yield text $"{f}="
                yield loop (path @ [Field f]) (pid ++ f) a
              if Seq.length args > 0 then yield text ")"
            ]
        | List(_, nds) -> 
            for i, a in nds do
              yield loop false (path @ [Index i]) (pid ++ string i) a
        | Record(_, nds) -> 
            for f, a in nds do
              if not (f.StartsWith("@")) then
                yield loop false (path @ [Field f]) (pid ++ f) a
        | Reference(kind, sel) -> yield Helpers.renderReference state trigger (path, (kind, sel))
        | Primitive(String s) -> yield text s
        | Primitive(Number n) -> yield text (string n)        
      ]

    loop false [] ""
    

  let rec update appstate state = function
    | MergeHistory when state.ForkedFrom.IsNone ->
        failwith "No history to merge into!"

    | MergeHistory ->
        let orig = state.ForkedFrom.Value
        update appstate orig (MergeEdits state.DocumentEdits)

    | ForkHistory ->
        { state with 
            DocumentEdits = state.DocumentEdits |> List.truncate (state.DisplayEditIndex + 1)
            EvaluatedEdits = []; ForkedFrom = Some state }

    | UndoLastEdit when not (List.isEmpty state.EvaluatedEdits) ->
        let nedits = state.EvaluatedEdits |> List.truncate (state.EvaluatedEdits.Length - 1) 
        { state with EvaluatedEdits = nedits; DisplayEditIndex = min state.DisplayEditIndex (state.DisplayEdits.Length - 2) }        

    | UndoLastEdit ->
        let nedits = state.DocumentEdits |> List.truncate (state.DocumentEdits.Length - 1) 
        { state with DocumentEdits = nedits; DisplayEditIndex = min state.DisplayEditIndex (state.DisplayEdits.Length - 2) }

    | Evaluate all -> 
        let extraEval = 
          if all then Eval.evaluateAll (Eval.webnicekEvaluateBuiltins appstate.DemoState.Data) state.FinalDocument 
          else Eval.evaluateOne (Eval.webnicekEvaluateBuiltins appstate.DemoState.Data) state.FinalDocument
        { state with 
            EvaluatedEdits = state.EvaluatedEdits @ extraEval              
            DisplayEditIndex = System.Int32.MaxValue }

    | Unevaluate -> 
        { state with EvaluatedEdits = []; DisplayEditIndex = min state.DisplayEditIndex (state.DocumentEdits.Length - 1) }        

    | MergeEdits edits ->
        let merged, hashMap = Merge.mergeHistories Merge.IgnoreConflicts state.DocumentEdits edits

        // Merge histories produces map that maps original edits to  new edits.
        // We use this to fix all the saved interactions... (I guess this is a bit hacky?
        // The alternative would be to keep git-like tree and merge in more complex ways.)
        let fixhist =
          try
            let doc = Apply.applyHistory state.Initial merged
            let mked ed = { Kind = ed; GroupLabel = ""; Dependencies = [] } 
            [ for n, oldhash, ops in Helpers.getSavedInteractions doc do
              // Update the saved base hash for the saved interactions
              match hashMap.TryGetValue(oldhash) with
              | true, (nhash, _) ->
                  let nhash = Primitive(String(nhash.ToString("x")))
                  yield RecordAdd([Field "saved-interactions"; Field n], "historyhash", None, None, nhash)
              | _ -> ()

              // Update the operations to new ones - if they have changed,
              // replace the interactions list in the saved interactions
              let newOps = 
                [ for hash, op in ops do 
                    match hashMap.TryGetValue(hash) with 
                    | true, (_, nops) -> yield! nops
                    | _ -> yield hash, op ]

              if newOps <> ops then
                yield RecordAdd([Field "saved-interactions"; Field n], "interactions", None, None, List("x-interaction-list", OrdList.empty ()))
                for i, (hash, op) in Seq.indexed newOps ->
                  ListAppend([Field "saved-interactions"; Field n; Field "interactions"], string i,
                    (if i = 0 then None else Some(string(i-1))), None, Represent.represent (Some hash) op) ]
            |> List.map mked
          with e -> Browser.Dom.console.error(e); []
        let merged = merged @ fixhist

        let evaluated = Eval.updateEvaluatedEdits state.DocumentEdits merged state.EvaluatedEdits                
        let state = { state with DocumentEdits = merged; EvaluatedEdits = evaluated } 
        { state with DisplayEditIndex = state.DocumentEdits.Length + state.EvaluatedEdits.Length - 1 }

    | MoveEditIndex d ->
        { state with DisplayEditIndex = max 0 (min (state.DisplayEdits.Length - 1) (state.DisplayEditIndex + d)) }

    | SetEditIndex i ->
        { state with DisplayEditIndex = i }

// --------------------------------------------------------------------------------------
// Edit history panel
// --------------------------------------------------------------------------------------

module History = 
  let update appstate state = function
    | ExtendSelection(dir) ->
        let nsel = set [ appstate.DocumentState.DisplayEditIndex; appstate.DocumentState.DisplayEditIndex + dir ]
        let other = 
          Seq.initInfinite (fun i -> appstate.DocumentState.DisplayEditIndex-(i*dir)) 
          |> Seq.takeWhile (state.SelectedEdits.Contains)
          |> set
        { state with SelectedEdits = nsel + other  }

    | ToggleFullList -> 
        { state with FullList = not state.FullList }
    | ToggleEditHistory -> 
        { state with Display = not state.Display }
    | ToggleEdit(i, true) ->
        { state with SelectedEdits = state.SelectedEdits.Add(i) }
    | ToggleEdit(i, false) ->
        { state with SelectedEdits = state.SelectedEdits.Remove(i) }
    | HighlightSelector sel ->
        { state with HighlightedSelector = sel }        
    | SelectNone ->
        { state with SelectedEdits = set [] }
    | SelectAll ->
        { state with SelectedEdits = set [ 0 .. appstate.DocumentState.DisplayEdits.Length - 1 ] }


  let formatNode state trigger path (nd:Node) = 
    let rec loop depth path nd = 
      match nd with 
      | _ when depth > 4 -> text "..."
      | Primitive(Number n) -> text (string n)
      | Primitive(String s) -> text s
      | Reference(kind, sel) -> Helpers.renderReference state trigger (path, (kind, sel))
      | List(tag, nds) -> h?span [] [
            yield text (tag + "[")
            for j, (i, nd) in Seq.indexed nds do 
              if j <> 0 then yield text ", "
              yield text $"{i}="
              yield loop (depth+1) (path @ [Index i]) nd
            yield text "]"
          ]
      | Record(tag, nds) -> h?span [] [
            yield text (tag + "{")
            for i, (f, nd) in Seq.indexed nds do 
              if i <> 0 then yield text ", "
              yield text $"{f}="
              yield loop (depth+1) (path @ [Field f]) nd
            yield text "}"
          ]
    loop 0 path nd

  let renderEdit state trigger saved (i, (histhash:int, ed)) = 
    let render rb n sel title = 
      h?tr [ 
          "class" => 
            "" +? (not saved && state.HistoryState.SelectedEdits.Contains(i), "checked") 
               +? (not saved && i = state.DocumentState.DisplayEditIndex, "selected")
        ] [ 
        h?td ["class" => "edidx"] [
          if saved || ed.Evaluated then text (string i) else
            h?a [ "href" => "javascript:;"; "click" =!> fun el _ ->
              let chk = state.HistoryState.SelectedEdits.Contains(i) |> not
              trigger(HistoryEvent(ToggleEdit(i, chk))) ] [ text (string i) ]
        ]
        h?td ["class" => "edname"] [ 
          h?a [ "class" => (if rb = KeepReferences then "value " + n else "struct " + n) +? (ed.Evaluated, "evaluated"); 
                "title" => title; "href" => "javascript:;"; "click" =!> Helpers.historyHashClickHandler state trigger histhash ] 
            [ text n ]
        ]
        h?td ["class" => "edref"; "title" => Format.formatReference (Absolute, sel) ] [ Helpers.renderAbsoluteReference state trigger sel ]
        h?td ["class" => "edhash"; "title" => (histhash.ToString("x")) ] [ Helpers.renderHistoryHash state trigger histhash ]
      ]
    let renderv = render KeepReferences
    match ed.Edit.Kind with 
    | PrimitiveEdit(sel, fn, None) -> renderv "edit" sel $"Apply transformation @{fn}"
    | PrimitiveEdit(sel, fn, Some arg) -> renderv "edit" sel $"Apply transformation @{fn}({arg})"
    | RecordAdd(sel, f, prev, succ, nd) -> renderv "addfield" sel $"Add field '{f}'"
    | UpdateTag(sel, t) -> renderv "retag" sel $"Update tag to '{t}'"
    | ListAppend(sel, i, prev, succ, nd) -> renderv "append" sel $"Append item with index '{i}'"
    | ListReorder(sel, perm) -> renderv "reorder" sel $"Reorder items using {perm}"
    | Copy(rk, tgt, src) -> render rk "copy" tgt $"Copy node from {Format.formatSelector src} to {Format.formatSelector tgt}"
    | WrapRecord(rk, id, tg, sel) -> render rk "wraprec" sel $"Wrap inside record <{tg}> as '{id}'"
    | WrapList(rk, tg, i, sel) -> render rk "wraplist" sel $"Wrap inside list <{tg}> with index '{i}'"
    | RecordRenameField(rk, sel, fold, fnew) -> render rk "updid" sel $"Rename field from '{fold}' to '{fnew}'"
    | ListDelete(sel, i) -> renderv "delitm" sel $"Delete list item at '{i}'"
    | RecordDelete(rk, sel, fld) -> render rk "delfld" sel $"Delete field '{fld}'"

  let renderHistory trigger state = 
    if not state.HistoryState.Display then [] else [
      h?div [ "class" => "edits" ] [
        let saved = Helpers.getSavedInteractions state.DocumentState.CurrentDocument
        let savedRows = saved |> List.sumBy (fun (_, _, ops) -> ops.Length + 2)
        for k, histhash, ops in saved do
          yield h?table [] [
            yield h?tr [] [
              h?th ["colspan" => "4"] [ text $"Saved • {k} ("; Helpers.renderHistoryHash state trigger (int histhash); text ")" ] 
            ]    
            let ops = [ for hash, op in ops -> hash, { Edit = op; Evaluated = false }]
            for ied in Seq.rev (Seq.indexed ops) -> 
              renderEdit state trigger true ied
          ]
          
        let truncatedCount = 18 - savedRows
        yield h?table [] [
          yield h?tr [] [
            h?th ["colspan" => "4"] [ text $"History • {state.DocumentState.DisplayEdits.Length} edits" ] 
          ]    
          let withHashAndIdxFull = Merge.withHistoryHash 0 (fun x -> x.Edit) state.DocumentState.DisplayEdits |> List.indexed |> List.rev  
          let withHashAndIdx = if state.HistoryState.FullList then withHashAndIdxFull else List.truncate truncatedCount withHashAndIdxFull
          let skipped = withHashAndIdxFull.Length - withHashAndIdx.Length
          for ied in withHashAndIdx -> renderEdit state trigger false ied
          yield h?tr [ "class" => "more" ] [ h?th ["colspan" => "4"] [ 
            h?a [ "href" => "javascript:;"; "click" =!> fun _ _ -> trigger(HistoryEvent(ToggleFullList)) ] [ 
              if skipped > 0 then text $"+ {skipped} more operations" else text "no more operations"
            ] 
          ] ]
        ]
      ] 
    ]

// --------------------------------------------------------------------------------------
// Keyboard shortcuts
// --------------------------------------------------------------------------------------

type Shortcut = 
  { Key : string 
    IconCode : string
    Header : string 
    Events : ApplicationEvent list }

module Shortcuts =
  let shortcuts = [
    { Key = "b"
      Header = "Copy marked document node(s)"
      IconCode = "las la-copy"
      Events = [ CommandEvent(CopyNode MarkedNode) ] }
    { Key = "c"
      Header = "Copy the current document node"
      IconCode = "las la-copy"
      Events = [ CommandEvent(CopyNode CurrentNode) ] }
    { Key = "d"
      Header = "Delete the current document node"
      IconCode = "las la-trash"
      Events = [ CommandEvent(CancelCommand); CommandEvent(TypeCommand "!x"); EnterCommand ] }
    { Key = "e"
      Header = "Evaluate all formulas"
      IconCode = "las la-play"
      Events = [ DocumentEvent(Evaluate(true)) ] }
    { Key = "f"
      Header = "Fork from current history"
      IconCode = "las la-code-branch"
      Events = [ DocumentEvent(ForkHistory) ] }
    { Key = "h"
      Header = "Toggle edit history view"
      IconCode = "las la-history"
      Events = [ HistoryEvent(ToggleEditHistory) ] }
    { Key = "m"
      Header = "Merge into the main branch"
      IconCode = "las la-code-branch"
      Events = [ DocumentEvent(MergeHistory) ] }
    { Key = "p"
      Header = "Toggle formula provenance view"
      IconCode = "las la-database"
      Events = [ ViewEvent(ToggleProvenanceHighlight) ] }
    { Key = "u"
      Header = "Toggle source code view"
      IconCode = "las la-code"
      Events = [ ViewEvent(ToggleViewSource) ] }
    { Key = "v"
      Header = "Paste copied at the current node"
      IconCode = "las la-paste"
      Events = [ CommandEvent(CancelCommand); CommandEvent(TypeCommand "!v*"); EnterCommand ] }
    { Key = "w"
      Header = "Paste copied at marked nodes"
      IconCode = "las la-paste"
      Events = [ CommandEvent(CancelCommand); CommandEvent(TypeCommand "!v"); EnterCommand ] }
    { Key = "t"
      Header = "Undo all evaluated edits"
      IconCode = "las la-stop"
      Events = [ DocumentEvent(Unevaluate) ] }
    { Key = "z"
      Header = "Undo last edit"
      IconCode = "las la-undo-alt"
      Events = [ DocumentEvent(UndoLastEdit) ] }
  ]

// --------------------------------------------------------------------------------------
// Command toolbox
// --------------------------------------------------------------------------------------

module Commands = 
  open Denicek.Parsec
  open Denicek.Parsec.Operators

  let isRecord = function Record _ -> true | _ -> false
  let isList = function List _ -> true | _ -> false
  let isString = function Primitive (String _) -> true | _ -> false
  let isNumber = function Primitive (Number _) -> true | _ -> false

  let (|NonEmpty|_|) (s:string) = 
    if System.String.IsNullOrEmpty(s) then None else Some s
  let (|StartsWith|_|) prefix (s:string) = 
    if s.StartsWith(prefix) then Some(s.Substring(prefix.Length)) else None

  let rec getFixedTemplatePrefix t = 
    match t with 
    | Fixed s -> Some s
    | Empty -> Some ""
    | Hole _ -> None
    | Repeat(t, _) -> getFixedTemplatePrefix t
    | Append ts -> 
        let prefix = 
          List.map getFixedTemplatePrefix ts 
          |> List.takeWhile Option.isSome
          |> List.choose id
        if List.isEmpty prefix then None
        else Some (String.concat "" prefix)

  let rec formatTemplate t = 
    match t with 
    | Fixed s -> h?strong [] [ text s ]
    | Append ts -> h?span [] [ for t in ts -> formatTemplate t ]
    | Hole s -> h?em [] [ text s ]
    | Empty -> text ""
    | Repeat(t, r) -> h?span [] [ text "("; formatTemplate t; text (")" + r) ]

  // Ordinary single command
  let command sk rb i l p = { SelectorKind = sk; ReferenceBehaviour = rb; Icon = i; Label = (fun _ -> text l); Parser = p }
  // Command where the label is generated based on app state when rendering (needed for highlighting selectors)
  let commandh sk rb i l p = { SelectorKind = sk; ReferenceBehaviour = rb; Icon = i; Label = (fun s -> h?span [] (l s)); Parser = p }
      
  let tagHole = P.hole "tag" P.ident
  let fieldHole = P.hole "field" (P.ident <|> P.atIdent)
  let numHole = P.hole "num" P.num
  let strHole = P.hole "str" P.str
  
  // Parser for selectors 
  let selPart = 
    ( ((P.ident <|> P.atIdent <|> P.dollarIdent) |> P.map Field) <|>
      (P.char '*' |> P.map (fun _ -> All)) <|>
      (P.keyword ".." |> P.map (fun _ -> DotDot)) <|>
      (P.char '#' <*>> P.ident |> P.map Index) ) |> P.hole "sel"
  
  let refHoleBase = 
    (P.oneOrMoreEnd (P.char '/' <*>> selPart) |> P.map (fun xs -> Absolute, xs)) <|>
    (P.char '/' |> P.map (fun xs -> Absolute, [] )) <|>
    (P.char '.' <*>> P.oneOrMoreEnd (P.char '/' <*>> selPart) |> P.map (fun xs -> Relative, xs)) <|>
    (P.keyword ".." <*>> P.oneOrMoreEnd (P.char '/' <*>> selPart) |> P.map (fun xs -> Relative, DotDot::xs))
    
  let refHole = P.hole "/sel" (refHoleBase <<*> P.char '/') <|> refHoleBase
        
  let recordTag = P.char '<' <*>> tagHole <<*> P.char '>'
  let listTag = P.char '[' <*>> fieldHole <<*> P.char ']'

  // When parsed, returns just a single edit
  let mapEd f = P.map (fun x -> EditRecommendation [[{ Kind = f x; Dependencies = []; GroupLabel = ""  }]] )
  // When parsed, returns a sequence of edits
  let mapEdg f = P.map (fun x -> EditRecommendation [[ for k in f x -> { Kind = k; Dependencies = []; GroupLabel = ""  } ]])
  // Returns potentially mutiple sequences of edits
  // (those have to be merged using the current as shared base)
  let mapEds f = P.map (fun x -> EditRecommendation(f x))

  let getCommands state trigger = [
    let RK, RU, RN = Some KeepReferences, Some UpdateReferences, None
    let CS, GS, NS = Some CurrentSelector, Some GeneralizedSelector, None
    let doc = state.DocumentState.FinalDocument 
    let cursorSel = state.ViewState.CursorSelector
    let genSel = state.ViewState.GeneralizedStructuralSelector
    let nd, ndTrace = trace cursorSel doc |> Seq.head

    // Wrapping element(s) in some ways
    yield command GS RU "las la-id-card" "Wrap marked elements as record field" 
      ( P.char '<' <*>> tagHole <<*> P.char ' ' <*> fieldHole <<*> P.keyword ">*" |> mapEd (fun (tag, fld) -> 
        WrapRecord(UpdateReferences, fld, tag, genSel) ))
    yield command GS RU "las la-list" "Wrap marked elements as list item" 
      ( P.char '[' <*>> tagHole <<*> P.char ' ' <*> fieldHole <<*> P.keyword "]*" |> mapEd (fun (tag, idx) -> 
        WrapList(UpdateReferences, tag, idx, genSel) )) 
    yield command CS RK "las la-id-card" "Wrap the current element as record field" 
      ( P.char '<' <*>> tagHole <<*> P.char ' ' <*> fieldHole <<*> P.keyword ">" |> mapEd (fun (tag, fld) -> 
        WrapRecord(KeepReferences, fld, tag, cursorSel) )) 
    yield command CS RK "las la-list" "Wrap the current element as list item" 
      ( P.char '[' <*>> tagHole <<*> P.char ' ' <*> fieldHole <<*> P.keyword "]" |> mapEd (fun (tag, idx) -> 
        WrapList(KeepReferences, tag, idx, cursorSel) )) 
        
    // Rename field, update tag
    match nd with 
    | List _ | Record _ ->
        yield command GS RN "las la-code" "Update tag of marked elements"
          ( P.keyword "!t* " <*>> tagHole |> mapEd (fun (newTag) ->
            UpdateTag(genSel, newTag) ))
        yield command CS RN "las la-code" "Update tag of the current element"
          ( P.keyword "!t " <*>> tagHole |> mapEd (fun (newTag) ->
            UpdateTag(cursorSel, newTag) ))
    | _ -> ()
    match ndTrace with 
    | Patterns.Last(_, Field fold) ->
        yield command GS RU "las la-i-cursor" "Rename fields containing marked elements" 
          ( P.keyword "!r* " <*>> fieldHole |> mapEd (fun (fld) ->
            RecordRenameField(UpdateReferences, List.dropLast genSel, fold, fld) ))
        yield command CS RK "las la-i-cursor" "Rename field containing the current element" 
          ( P.keyword "!r " <*>> fieldHole |> mapEd (fun (fld) ->
            RecordRenameField(KeepReferences, List.dropLast cursorSel, fold, fld) ))
    | _ -> ()

    // Reorder list items
    match List.rev cursorSel with
    | (Index idx)::listSelRev ->
      let listSel = List.rev listSelRev
      let genListSel = Helpers.generalizeToStructuralSelector listSel
      let indices = match selectSingle listSel doc with List(_, nds) -> Array.ofSeq (Seq.map fst nds) | _ -> [||]
      let listLen = indices.Length
      let i = match Array.tryFindIndex ((=) idx) indices with Some i -> i | _ -> failwith "getCommands - Item at a given index not found"
      if i > 0 then
        yield command CS RN "las la-caret-up" "Move the current list item up"
          ( P.keyword "!u" |> mapEd (fun _ ->
            let perm = [for j in 0 .. listLen - 1 -> indices.[if j = i-1 then i elif j = i then i-1 else j ]]
            ListReorder(listSel, perm) ))
        yield command GS RN "las la-caret-up" "Move marked list items up"
          ( P.keyword "!u*" |> mapEd (fun _ ->
            let perm = [for j in 0 .. listLen - 1 -> indices.[if j = i-1 then i elif j = i then i-1 else j ]]
            ListReorder(genListSel, perm) ))
      if i < listLen - 1 then
        yield command CS RN "las la-caret-down" "Move the current list item down"
          ( P.keyword "!d" |> mapEd (fun _ ->
            let perm = [for j in 0 .. listLen - 1 -> indices.[if j = i+1 then i elif j = i then i+1 else j ]]
            ListReorder(listSel, perm) ))
        yield command GS RN "las la-caret-down" "Move marked list items down"
          ( P.keyword "!d*" |> mapEd (fun _ ->
            let perm = [for j in 0 .. listLen - 1 -> indices.[if j = i+1 then i elif j = i then i+1 else j ]]
            ListReorder(genListSel, perm) ))
    | _ -> ()
    
    // Delete current or marked element(s)
    match ndTrace with 
    | Patterns.Last(_, Field fold) ->
        yield command GS RU "las la-trash" "Delete currently marked record fields" 
          ( P.keyword "!x*" |> mapEd (fun (_) -> RecordDelete(UpdateReferences, List.dropLast genSel, fold) ))
        yield command CS RK "las la-trash" "Delete the currently selected record field" 
          ( P.keyword "!x" |> mapEd (fun (_) -> RecordDelete(KeepReferences, List.dropLast cursorSel, fold) ))
    | Patterns.Last(_, Index idx) ->
        yield command GS RN "las la-trash" "Delete currently marked list items" 
          ( P.keyword "!x*" |> mapEd (fun (_) -> ListDelete(List.dropLast genSel, idx) ))
        yield command CS RN "las la-trash" "Delete the currently selected list item" 
          ( P.keyword "!x" |> mapEd (fun (_) -> ListDelete(List.dropLast cursorSel, idx) ))
    | _ -> ()

    // Copy, paste & save edits actions
    match state.CommandState.CopySource with 
    | None -> ()
    | Some src ->
        yield command GS RU "las la-paste" "Paste copied at marked locations"
          ( P.keyword "!v*" |> mapEd (fun (_) -> 
            Copy(UpdateReferences, genSel, src) ))
        yield command CS RK "las la-paste" "Paste copied at the current location"
          ( P.keyword "!v" |> mapEd (fun (_) -> 
            Copy(KeepReferences, cursorSel, src) ))

    if not (state.HistoryState.SelectedEdits.IsEmpty) then 
        let editsWithHash = state.DocumentState.DocumentEdits |> Merge.withHistoryHash 0 id 
        let recordedEds = [ for i in Seq.sort state.HistoryState.SelectedEdits -> editsWithHash.[i] ]
        let histHash = recordedEds |> Seq.last |> fst
        yield command NS RN "las la-save" "Save selected edits in the document"
          ( P.keyword "!s " <*>> (P.hole "field" P.ident) |> mapEdg (fun (fld) ->
            [ if select [Field "saved-interactions"] doc = [] then
                yield RecordAdd([], "saved-interactions", None, None, Record("x-saved-interactions", OrdList.empty ()))
              yield RecordAdd([Field "saved-interactions"], fld, None, None,
                Record("x-interaction", OrdList.ofList [ 
                  "historyhash", Primitive(String(histHash.ToString("x"))); 
                  "interactions", List("x-interaction-list", OrdList.empty ()) ]))
              for i, (hash, op) in Seq.indexed recordedEds ->
                ListAppend([Field "saved-interactions"; Field fld; Field "interactions"], 
                  string i, (if i = 0 then None else Some(string(i-1))), None, 
                    Represent.represent (Some hash) op) ] ))
             
    // The following are value edits regardless of to what they are applied
    // But it may be useful to apply them to all marked nodes. We use '+' in the notation 
    // instead of '*' to indicate this. (We may want to allow '+' for other commands..)
    for sel, sk, rb, kind in [genSel, GS, RU, MarkedNode; cursorSel, CS, RK, CurrentNode] do
      let cr, cl = 
        if kind = CurrentNode then "the current record", "the current list"
        else "marked records", "marked lists"
      let assignSymbol = if kind = CurrentNode then P.keyword "=" else P.keyword "*="
      let fieldAssignment = P.char ':' <*>> fieldHole <<*> assignSymbol
      
      // Add field of some kind to a record
      match nd with 
      | Record(_, nds) ->
        let pred = OrdList.tryLastKey nds
        match state.CommandState.CopySource with
        | None -> ()
        | Some src ->
            yield command sk rb "las la-paste" ("Add copied node to " + cr)
              ( fieldAssignment <<*> P.keyword "!v" |> mapEdg (fun (fld) ->
                [ RecordAdd(sel, fld, pred, None, Primitive(String ""))
                  Copy(rb.Value, sel @ [Field fld], src) ] ))
        yield command sk rb "las la-id-card" ("Add record field to " + cr)
          ( fieldAssignment <*> recordTag |> mapEd (fun (fld, tag) ->
            RecordAdd(sel, fld, pred, None, Record(tag, OrdList.empty ())) ))
        yield command sk rb "las la-list" ("Add list field to " + cr)
          ( fieldAssignment <*> listTag |> mapEd (fun (fld, tag) ->
            RecordAdd(sel, fld, pred, None, List(tag, OrdList.empty ())) ))
        yield command sk rb "las la-link" ("Add reference field to " + cr)
          ( fieldAssignment <*> refHole |> mapEd (fun (fld, ref) ->
            RecordAdd(sel, fld, pred, None, Reference(ref)) ))
        yield command sk rb "las la-hashtag" ("Add numerical field to " + cr)
          ( fieldAssignment <*> numHole |> mapEd (fun (fld, num) ->
            RecordAdd(sel, fld, pred, None, Primitive(Number (int num))) ))
        yield command sk rb "las la-font" ("Add string field to " + cr)
          ( fieldAssignment <*> strHole |> mapEd (fun (fld, str) ->
            RecordAdd(sel, fld, pred, None, Primitive(String str)) ))
      | _ -> ()

      // Add item of some kind to a list
      match nd with 
      | List(_, children) ->
        let pred = OrdList.tryLastKey children
        match state.CommandState.CopySource with
        | None -> ()
        | Some src ->
            yield command sk rb "las la-paste" ("Add copied node to " + cl)
              ( fieldAssignment <<*> P.keyword "!v" |> mapEdg (fun idx ->
                [ ListAppend(sel, idx, pred, None, Primitive(String ""))
                  Copy(KeepReferences, sel @ [Index idx], src) ]))
        yield command sk rb "las la-id-card" ("Add record item to " + cl)
          ( fieldAssignment <*> recordTag |> mapEd (fun (idx, tag) ->
            ListAppend(sel, idx, pred, None, Record(tag, OrdList.empty ())) ))
        yield command sk rb "las la-list" ("Add list item to " + cl)
          ( fieldAssignment <*> listTag |> mapEd (fun (idx, tag) ->
            ListAppend(sel, idx, pred, None, List(tag, OrdList.empty ())) ))
        yield command sk rb "las la-hashtag" ("Add numerical item to " + cl)
          ( fieldAssignment <*> numHole |> mapEd (fun (idx, num) ->
            ListAppend(sel, idx, pred, None, Primitive(Number (int num))) ))
        yield command sk rb "las la-font" ("Add string item to " + cl)
          ( fieldAssignment <*> strHole |> mapEd (fun (idx, str) ->
            ListAppend(sel, idx, pred, None, Primitive(String str)) ))
      | _ -> ()
      
    // Built-in transformations of primitive values
    // (these are also only value edits, like RecordAdd/ListAppend above)
    for sel, sk, rb, kind in [genSel, GS, RN, MarkedNode; cursorSel, CS, RN, CurrentNode] do
      let lbl, pAst = 
        if kind = CurrentNode then " (current)", P.unit ()
        else " (marked)", P.char '*' |> P.map ignore
      if isString nd || isNumber nd then
        for t in Apply.transformations do
          yield command sk rb "las la-at" (t.Label + lbl)
            ( P.char '@' <*> P.keyword t.Key <*> pAst <*>> t.Args |> mapEd (fun arg ->
              PrimitiveEdit(sel, t.Key, arg) )) 
              
    // Saved interactions - generate nested completions
    // (one for applying to cursor, one for applying to all marked)
    for t, _, ops in Helpers.getSavedInteractions doc do
      let ops = List.map snd ops
      yield command NS RN "las la-at" ("Apply " + t + " as recorded")
        ( P.keyword $"@{t}" |> mapEds (fun _ -> [ Helpers.generalizeSaved t ops ]) )
      yield command CS RN "las la-at" ("Apply " + t + " to current")
        ( P.keyword $"@{t}!" |> P.map (fun _ -> 
            NestedRecommendation [
              for i, prefix in Seq.indexed (Helpers.getTargetSelectorPrefixes ops) do 
                yield commandh CS RN "las la-at" (fun state -> [text "Using current as "; Helpers.renderAbsoluteReference state trigger prefix])
                  ( P.keyword $"@{t}! {string i}" |> mapEds (fun _ ->
                    Helpers.applySavedInteraction t doc cursorSel prefix None ops )) ]
        ))
      yield command GS RN "las la-at" ("Apply " + t + " to marked")
        ( P.keyword $"@{t}*" |> P.map (fun _ -> 
            NestedRecommendation [
              for i, prefix in Seq.indexed (Helpers.getTargetSelectorPrefixes ops) do 
                yield commandh GS RN "las la-at" (fun state -> [text "Using current as "; Helpers.renderAbsoluteReference state trigger prefix])
                  ( P.keyword $"@{t}* {string i}" |> mapEds (fun _ ->
                    Helpers.applySavedInteraction t doc genSel prefix None ops ))  ]
        ))
      yield command GS RN "las la-at" ("Apply " + t + " to some marked")
        ( P.keyword $"@{t}?" |> P.map (fun _ -> 
            NestedRecommendation [
              for i, prefix in Seq.indexed (Helpers.getTargetSelectorPrefixes ops) do 
                yield commandh GS RN "las la-at" (fun state -> [text "Using current as "; Helpers.renderAbsoluteReference state trigger prefix ])
                  ( P.keyword $"@{t}? {string i} " <*>> refHole |> mapEds (fun cond ->
                    Helpers.applySavedInteraction t doc genSel prefix (Some cond) ops )) ]
        ))
  ]

  let parseCommand state = 
    let cmdState = state.CommandState
    let recm = cmdState.KnownRecommendations |> List.tryPick (fun cmd -> 
        match P.run cmd.Parser cmdState.Command with 
        | Parsed(ed, []) -> Some(ed)
        | _ -> None )
    match recm with 
    | None when cmdState.SelectedRecommendation = -1 -> 
        CompleteCommand("")
    | None -> 
        let cmd, _ = cmdState.Recommendations.[cmdState.SelectedRecommendation]
        CompleteCommand(defaultArg (getFixedTemplatePrefix (P.getTemplate cmd.Parser)) "")
    | Some(r) -> r
    
  let scrollIntoView = function
    | Element(ns, tag, attr, c, _) -> 
        Element(ns, tag, attr, c, Some(fun el -> el.scrollIntoView(false)))
    | dom -> dom

  let renderCommand trigger state i entered c t = 
    let selected = i = state.CommandState.SelectedRecommendation          
    let el = 
      h?li [ 
        "class" => "" +? (selected, "selected") 
          +? (c.SelectorKind = Some GeneralizedSelector, "igensel") 
          +? (c.SelectorKind = Some CurrentSelector, "icursel") 
        "mouseover" =!> fun _ _ -> trigger(CommandEvent(SetRecommendation i))
        "click" =!> fun _ _ -> trigger(EnterCommand)
      ] [
        h?div [ "class" => "icon" ] [ h?i [ "class" => c.Icon ] [] ]
        h?div [ "class" => "details" ] [
          h?h4 [] [ c.Label state ]
          h?kbd [ ] [ 
            h?span ["class" => "entered"] [ text entered ]
            formatTemplate t ]
          ]
      ] 
    el //if selected then scrollIntoView el else el

  let renderCommandHelp trigger state = 
    let cmd = state.CommandState.Command
    h?div [ ] [
      h?div [ "class" => "cmd" ] [ text cmd ]
      h?ul [] [ 
        for i, (c, t) in Seq.indexed (state.CommandState.Recommendations) ->
          if cmd.StartsWith("?") then renderCommand trigger state i "" c t
          else renderCommand trigger state i cmd c t 
      ] 
    ]

  let renderAltHelp trigger = 
    h?div [ ] [
      h?ul [] [ 
        for sc in Shortcuts.shortcuts ->
          h?li [ 
            "click" =!> fun _ _ -> for evt in sc.Events do trigger(evt)
          ] [
            h?div [ "class" => "icon" ] [ h?i [ "class" => sc.IconCode ] [] ]
            h?div [ "class" => "details" ] [
              h?h4 [] [ text $"Alt + {sc.Key.ToUpper()}" ]
              h?kbd [] [ text sc.Header ]
            ]
          ] 
        ] 
    ]

  let renderContext (id:string) state trigger =
    if state.CommandState.Command = "" && not state.CommandState.AltMenuDisplay then [] else
    let cur = Browser.Dom.document.querySelectorAll($"#{id} .cursor")
    if cur.length = 0 then [] else
    let cursorRect = cur.[0].getBoundingClientRect()
    let left, top = cursorRect.left, cursorRect.bottom+20.0+Browser.Dom.window.scrollY  
    let altMenu = state.CommandState.AltMenuDisplay
    [ h?div [ "class" => "ctx" +? (altMenu, "altmenu"); "style" => $"left:{left}px;top:{top}px" ] [ 
        h?div [ ] [ 
          if altMenu then renderAltHelp trigger
          else renderCommandHelp trigger state 
        ] 
    ] ]

  let updateRecommendations reset appstate trigger state = 
    let state = 
      if reset then 
        let cmds = getCommands appstate trigger
        { state with KnownRecommendations = cmds }
      else state
    match state.Command with
    | "" -> 
        { state with SelectedRecommendation = -1; Recommendations = [] }
    | StartsWith "?" query ->
        let query = query.ToLower()
        let recs = state.KnownRecommendations |> List.choose (fun c -> 
          if (innerText (c.Label appstate)).ToLower().Contains(query) then 
            Some(c, P.getTemplate c.Parser)
          else None )  
        { state with SelectedRecommendation = 0; Recommendations = recs }
    | cmd ->
        let recs = state.KnownRecommendations |> List.choose (fun c -> 
          match P.run c.Parser cmd with 
          | Parsed(_, []) -> Some(c, Empty)
          | Partial t -> Some(c, t)
          | _ -> None )
        { state with SelectedRecommendation = 0; Recommendations = recs }

  let chooseRecommendation state =
    let rcm, tmpl = state.Recommendations.[state.SelectedRecommendation]
    let cmd = getFixedTemplatePrefix tmpl |> Option.get
    let tmpl = match P.run rcm.Parser cmd with Partial t -> t | _ -> Empty
    { state with 
        SelectedRecommendation = 0; Recommendations = [ rcm, tmpl ]; 
          KnownRecommendations = [ rcm ]; Command = cmd }
    
  let update appstate trigger state = function
    | ToggleAltMenu alt ->
        { state with AltMenuDisplay = alt }
    | CancelCommand -> 
        { state with Command = "" }
    | BackspaceCommand -> 
        ( if state.Command.Length <= 1 then { state with Command = "" }
          else { state with Command = state.Command.[0 .. state.Command.Length-2] } )
        |> updateRecommendations false appstate trigger
    | TypeCommand c -> 
        { state with Command = state.Command + c } 
        |> updateRecommendations (state.Command = "") appstate trigger
    | NextRecommendation ->
        let idx = (state.SelectedRecommendation + 1) % state.Recommendations.Length
        { state with SelectedRecommendation = idx }
    | PreviousRecommendation ->
        let idx = (state.SelectedRecommendation - 1 + state.Recommendations.Length) % state.Recommendations.Length
        { state with SelectedRecommendation = idx }
    | SetRecommendation idx -> 
        { state with SelectedRecommendation = idx }    
    | CopyNode(CurrentNode) ->
        { state with CopySource = Some appstate.ViewState.CursorSelector } 
    | CopyNode(MarkedNode) ->
        { state with CopySource = Some appstate.ViewState.GeneralizedStructuralSelector } 
    
// --------------------------------------------------------------------------------------
// View and navigation
// --------------------------------------------------------------------------------------

module View = 
  let updateStructuralSelector state = 
    let genSel = Helpers.generalizeToStructuralSelector state.CursorSelector
    { state with GeneralizedStructuralSelector = genSel }

  let locations nd : seq<Cursor * Selectors> = 
    let rec loop loc sel nd = seq {
      match nd with 
      | Primitive(String s) -> 
          yield (loc, Before), sel
          yield (loc, After), sel
      | Primitive(Number n) ->
          yield (loc, Before), sel
          yield (loc, After), sel
      | Record(tag, nds) ->
          yield (loc, Before), sel
          for i, (k, v) in Seq.indexed nds do 
            yield! loop (i::loc) (Field k::sel) v
          yield (loc, After), sel
      | List(tag, nds) ->
          yield (loc, Before), sel
          for j, (i, v) in Seq.indexed nds do 
            yield! loop (j::loc) (Index i::sel) v
          yield (loc, After), sel
      | Reference _ ->
          yield (loc, Before), sel
          yield (loc, After), sel
      }
    loop [] [] nd
    |> Seq.map (fun ((loc, md), sel) -> (List.rev loc, md), List.rev sel)

  let moveCursor doc cur dir = 
    let locs = (locations doc).GetEnumerator()
    let rec back prev =
      if locs.MoveNext() then
        if fst locs.Current = cur then prev
        else back (Some locs.Current)
      else None
    let rec forw () = 
      if locs.MoveNext() then
        if fst locs.Current = cur then 
          if locs.MoveNext() then Some locs.Current else None
        else forw ()
      else None
    let orFirst = Option.defaultWith (fun _ -> Seq.head (locations doc))
    let orLast = Option.defaultWith (fun _ -> Seq.last (locations doc))
    match dir, cur with
    | Previous, (loc, After) -> locations doc |> Seq.tryFind (fun (c, _) -> c = (loc, Before)) |> orFirst
    | Next, (loc, Before) -> locations doc |> Seq.tryFind (fun (c, _) -> c = (loc, After)) |> orLast
    | Previous, _ 
    | Backward, _ -> back None |> orFirst
    | Next, _
    | Forward, _ -> forw () |> orLast

  let fixCursor doc state = 
    let locs = locations doc |> dict
    let rec loop ((curi, curm) as cur) =
      if locs.ContainsKey(cur) then cur, locs.[cur]
      else loop (curi.[0 .. curi.Length - 2], curm)
    let cursorLoc, cursorSel = loop state.CursorLocation
    { state with CursorSelector = cursorSel; CursorLocation = cursorLoc } |> updateStructuralSelector

  let renderLocationInfo state = [
    let traces = trace state.ViewState.CursorSelector state.DocumentState.CurrentDocument |> List.ofSeq
    match traces with 
    | []-> yield h?span [] [ text "(invalid location)" ]
    | (nd, trc)::_ ->
      for nd, s in trc do
        yield h?span [] [
          match nd with 
          | Record(t, _) | List(t, _) -> yield h?strong [] [ text t ]
          | _ -> ()
          match s with 
          | DotDot -> failwith "renderLocationInfo: Expected normalized reference"
          | Index i -> yield text $"[{i}]"
          | All -> yield text $"[*]"
          | Field f when f.[0] = '=' -> yield text ""
          | Field f -> yield text ("." + f)
        ]
        yield h?i [ "class" => "la la-long-arrow-alt-right" ] []
      yield h?span [] [ 
        let pf = if snd state.ViewState.CursorLocation = After then "(right)" else "(left)" 
        match nd with 
        | Record(t, _) -> text $"{pf} record {t}"
        | List(t, _) -> text $"{pf} list {t}"
        | Primitive(String s) -> text $"{pf} string '{s}'"
        | Primitive(Number n) -> text $"{pf} number '{n}'"
        | Reference(k, r) -> text $"{pf} reference '{r}'"
      ]
    ]

  let rec update appstate state = function
    | ToggleProvenanceHighlight ->
        match state.ProvenanceSelectors with 
        | _::_ -> { state with ProvenanceSelectors = [] }
        | [] ->
            let nds = select state.CursorSelector appstate.DocumentState.CurrentDocument
            let collectSels = fold (fun _ nd st ->
              match nd with 
              | Reference(_, sels) -> sels::st
              | _ -> st) 
            let allSels = List.fold collectSels [] nds
            { state with ProvenanceSelectors = allSels }

    | ToggleViewSource ->
        match state.ViewSourceSelector with 
        | None -> { state with ViewSourceSelector = Some state.CursorSelector }
        | Some _ -> { state with ViewSourceSelector = None }
  
    | MoveCursor dir ->      
        let ncur, nsel = moveCursor appstate.DocumentState.CurrentDocument state.CursorLocation dir
        let state = { state with CursorLocation = ncur; CursorSelector = nsel } |> updateStructuralSelector
        // Make sure the cursor is pointing to a visible thing
        let _, tr = trace nsel appstate.DocumentState.CurrentDocument |> Seq.exactlyOne
        match state.ViewSourceSelector with 
        | Some srcSel when prefix srcSel nsel -> 
            // The current location is inside view source region
            state 
        | _ ->
            // If it is pointing to a hidden thing, move further
            let hidden = tr |> List.exists (function 
              | _, Field(s) when s.StartsWith("@") -> true
              | _, Field("saved-interactions") -> true
              | Record("input", _), _ -> true
              | Record("button", _), _ -> true
              | _ -> false)
            if hidden then update appstate state (MoveCursor dir)
            else state

// --------------------------------------------------------------------------------------
// Demos
// --------------------------------------------------------------------------------------
  
module Demos = 
  let update appstate state = function
    | LoadDemos(ds, data) -> { Demos = Some ds; Data = data }

  let renderDemos trigger state = h?div [] [
    h?header ["style" => "padding-bottom:0px"] [ 
      h?strong [] [ text "Tools:" ]
      h?a ["href" => "javascript:;"; "click" =!> fun _ _ -> 
        trigger(DocumentEvent(Evaluate(false))) ] [text "eval step"]
      h?a ["href" => "javascript:;"; "click" =!> fun _ _ -> 
        trigger(DocumentEvent(Evaluate(true))) ] [text "eval all"]
      h?label [] [ 
        h?input ["type" => "checkbox"; "class" => "alt-hints"; "checked" => "checked" ] []
        text "Alt hint enabled" 
      ]
    ]
    h?header [] [ 
      yield h?strong [] [ text "Demo: "]
      match state.DemoState.Demos with 
      | None ->
          yield text "Loading..."
      | Some demos -> 
          for d, s, alts in demos do
            yield h?a [ "href" => "#"; "click" =!> fun _ _ -> 
              let s = { s with DemoState = state.DemoState }
              trigger(ResetState s) ] [ text d ] 
            if not (List.isEmpty alts) then yield h?span ["class" => "alts"] [
              yield text " ("
              for i, (l, ops) in List.indexed alts do 
                if i <> 0 then yield text ", "
                yield h?a [ "href" => "#"; "click" =!> fun _ _ -> 
                  trigger(DocumentEvent(MergeEdits(ops))) ] [ text l ] 
              yield text ")"
            ]
    ]
  ]

// --------------------------------------------------------------------------------------
// Application - global event handling and rendering
// --------------------------------------------------------------------------------------

let updateDocument docState = 
  let displayEdits = 
    [ for e in docState.DocumentEdits do yield { Edit = e; Evaluated = false }
      for e in docState.EvaluatedEdits do yield { Edit = e; Evaluated = true } ]
  let displayEditIndex = min docState.DisplayEditIndex (displayEdits.Length-1)
  let currentDoc = try displayEdits.[0 .. displayEditIndex] |> List.map (fun x -> x.Edit) |> Apply.applyHistory docState.Initial with e -> Browser.Dom.console.error(e); rcd "root"
  let finalDoc = try displayEdits |> List.map (fun x -> x.Edit) |> Apply.applyHistory docState.Initial with e -> Browser.Dom.console.error(e); rcd "root"
  { docState with 
      DisplayEdits = displayEdits; DisplayEditIndex = displayEditIndex
      CurrentDocument = currentDoc; FinalDocument = finalDoc 
      FinalHash = Merge.hashEditList 0 docState.DocumentEdits }

let rec tryEnterCommand trigger state = 
  match Commands.parseCommand state with
  | EditRecommendation(eds) ->      
      // If we get multiple groups of edits, we append each to the end of the current
      // list of edits and merge them - otherwise they interact badly
      // (e.g. if we remove items at index 0,1,2..., the first edit changes indices)
      let addToCurrent eds = state.DocumentState.DocumentEdits @ eds
      let histories = List.map addToCurrent eds
      let merge docState eds = Document.update state docState (MergeEdits(eds))
      let docState = histories |> List.fold merge state.DocumentState
      let docState = docState |> updateDocument
      let cmdState = { state.CommandState with Command = ""; SelectedRecommendation = -1 }
      let viewState = View.fixCursor state.DocumentState.CurrentDocument state.ViewState
      { state with ViewState = viewState; DocumentState = docState; CommandState = cmdState } 

  | NestedRecommendation(opts) ->
      let cmdState = 
        { state.CommandState with KnownRecommendations = opts }
        |> Commands.updateRecommendations false state trigger
      { state with CommandState = cmdState } 

  | CompleteCommand prefix -> 
      if prefix.StartsWith(state.CommandState.Command) && prefix.Length > state.CommandState.Command.Length then 
        let complete = prefix.Substring(state.CommandState.Command.Length)
        { state with CommandState = Commands.update state trigger state.CommandState (TypeCommand complete) }
        |> tryEnterCommand trigger
      else state


let rec update state trigger e = 
  match e with 
  | ResetState s -> s
  | ViewEvent e -> { state with ViewState = View.update state state.ViewState e }
  | CommandEvent e -> { state with CommandState = Commands.update state trigger state.CommandState e }
  | HistoryEvent e -> { state with HistoryState = History.update state state.HistoryState e }
  | DemoEvent e -> { state with DemoState = Demos.update state state.DemoState e }

  | DocumentEvent e ->
      // Undo operation can break cursor location, so we fix it here
      // (this is a bit ugly, but it cannot be done in Doc.update)
      let docState = Document.update state state.DocumentState e |> updateDocument
      let viewState = View.fixCursor docState.CurrentDocument state.ViewState
      { state with DocumentState = docState; ViewState = viewState }

  | EnterCommand when state.CommandState.Command.StartsWith("?") ->
      { state with CommandState = Commands.chooseRecommendation state.CommandState } 
      |> tryEnterCommand trigger
  | EnterCommand -> 
      state |> tryEnterCommand trigger

let render id trigger state = 
  h?div [] [
    Demos.renderDemos trigger state 
    h?div [ "class" => "loc" ] (View.renderLocationInfo state)    
    h?div [ "class" => "main" ] [
      yield h?div [ "class" => "doc" ] [
        let doc = state.DocumentState.CurrentDocument // TODO: Restore... Matcher.applyMatchers state.CurrentDocument 
        yield Document.renderDocument state trigger doc
      ]
      yield! Commands.renderContext id state trigger
      yield! History.renderHistory trigger state
    ]
    h?script [ "type" => "application/json"; "id" => "serialized-selection" ] [
      let nodes = state.HistoryState.SelectedEdits |> Seq.map (fun i -> Represent.represent None state.DocumentState.DocumentEdits.[i])
      text (Serializer.nodesToJsonString nodes)
    ]
    h?script [ "type" => "application/json"; "id" => "serialized" ] [
      let nodes = state.DocumentState.DocumentEdits |> List.map (Represent.represent None)
      text (Serializer.nodesToJsonString nodes)
    ]
  ]

// --------------------------------------------------------------------------------------
// Logging of events for essay replays
// --------------------------------------------------------------------------------------

module EventLogger = 
  open Denicek.Serializer

  // Serializing application events (for the purpose of essay replays)

  let jsObj (fields:(string * obj) list) : obj = Fable.Core.JsInterop.createObj fields
  let jnull : obj = null

  let selsToJson (sels:Selectors) =
    box [| for s in sels -> Serializer.selToJson s |]

  let selsOptToJson = function
    | Some sels -> selsToJson sels
    | None -> jnull

  let editsToJson (eds:Edit list) =
    box [| for ed in eds -> Serializer.nodeToJson (Represent.represent None ed) |]

  let serializeViewEvent = function
    | MoveCursor m ->
        let dir = match m with Backward -> "backward" | Forward -> "forward" | Previous -> "previous" | Next -> "next"
        jsObj [ "kind", box "moveCursor"; "direction", box dir ]
    | ToggleViewSource -> jsObj [ "kind", box "toggleViewSource" ]
    | ToggleProvenanceHighlight -> jsObj [ "kind", box "toggleProvenanceHighlight" ]

  let serializeHistoryEvent = function
    | HighlightSelector sel -> jsObj [ "kind", box "highlightSelector"; "selector", selsOptToJson sel ]
    | ToggleEdit(i, b) -> jsObj [ "kind", box "toggleEdit"; "index", box i; "value", box b ]
    | ExtendSelection d -> jsObj [ "kind", box "extendSelection"; "delta", box d ]
    | SelectAll -> jsObj [ "kind", box "selectAll" ]
    | SelectNone -> jsObj [ "kind", box "selectNone" ]
    | ToggleEditHistory -> jsObj [ "kind", box "toggleEditHistory" ]
    | ToggleFullList -> jsObj [ "kind", box "toggleFullList" ]

  let serializeCommandEvent =
    let copySource = function CurrentNode -> "current" | MarkedNode -> "marked"
    function
    | CancelCommand -> jsObj [ "kind", box "cancelCommand" ]
    | BackspaceCommand -> jsObj [ "kind", box "backspaceCommand" ]
    | TypeCommand s -> jsObj [ "kind", box "typeCommand"; "text", box s ]
    | PreviousRecommendation -> jsObj [ "kind", box "previousRecommendation" ]
    | NextRecommendation -> jsObj [ "kind", box "nextRecommendation" ]
    | SetRecommendation i -> jsObj [ "kind", box "setRecommendation"; "index", box i ]
    | CopyNode src -> jsObj [ "kind", box "copyNode"; "source", box (copySource src) ]
    | ToggleAltMenu b -> jsObj [ "kind", box "toggleAltMenu"; "value", box b ]

  let serializeDocumentEvent = function
    | UndoLastEdit -> jsObj [ "kind", box "undoLastEdit" ]
    | Evaluate all -> jsObj [ "kind", box "evaluate"; "all", box all ]
    | MergeEdits eds -> jsObj [ "kind", box "mergeEdits"; "edits", editsToJson eds ]
    | SetEditIndex i -> jsObj [ "kind", box "setEditIndex"; "index", box i ]
    | MoveEditIndex i -> jsObj [ "kind", box "moveEditIndex"; "offset", box i ]
    | ForkHistory -> jsObj [ "kind", box "forkHistory" ]
    | MergeHistory -> jsObj [ "kind", box "mergeHistory" ]
    | Unevaluate -> jsObj [ "kind", box "unevaluate" ]

  let serializeCursor ((path, modif):Cursor) =
    let m = match modif with Before -> "before" | After -> "after"
    jsObj [ "path", box [| for i in path -> box i |]; "modifier", box m ]

  let serializeAppEvent (e:ApplicationEvent) : obj option =
    match e with
    | ViewEvent ev -> jsObj [ "kind", box "view"; "event", serializeViewEvent ev ] |> Some
    | HistoryEvent ev -> jsObj [ "kind", box "history"; "event", serializeHistoryEvent ev ] |> Some
    | CommandEvent ev -> jsObj [ "kind", box "command"; "event", serializeCommandEvent ev ] |> Some
    | DocumentEvent ev -> jsObj [ "kind", box "document"; "event", serializeDocumentEvent ev ] |> Some
    | EnterCommand -> jsObj [ "kind", box "enterCommand" ] |> Some
    | ResetState _ | DemoEvent _ -> None

  // Deserializing application events (inverse of 'serializeAppEvent')

  let selsFromJson o = [ for s in unbox<obj[]> o -> selFromJson s ]
  let selsOptFromJson o = if isNull o then None else Some(selsFromJson o)
  let editsFromJson o = nodesFromJson o |> List.collect (Represent.unrepresent >> List.map fst)

  let deserializeViewEvent o : ViewEvent =
    match o?kind with
    | "moveCursor" ->
        MoveCursor(match o?direction with
                   | "backward" -> Backward | "forward" -> Forward
                   | "previous" -> Previous | "next" -> Next
                   | d -> failwith $"deserializeViewEvent: unknown direction '{d}'")
    | "toggleViewSource" -> ToggleViewSource
    | "toggleProvenanceHighlight" -> ToggleProvenanceHighlight
    | k -> failwith $"deserializeViewEvent: unexpected kind '{k}'"

  let deserializeHistoryEvent o : HistoryEvent =
    match o?kind with
    | "highlightSelector" -> HighlightSelector(selsOptFromJson o?selector)
    | "toggleEdit" -> ToggleEdit(o?index, o?value)
    | "extendSelection" -> ExtendSelection(o?delta)
    | "selectAll" -> SelectAll
    | "selectNone" -> SelectNone
    | "toggleEditHistory" -> ToggleEditHistory
    | "toggleFullList" -> ToggleFullList
    | k -> failwith $"deserializeHistoryEvent: unexpected kind '{k}'"

  let deserializeCommandEvent o : CommandEvent =
    match o?kind with
    | "cancelCommand" -> CancelCommand
    | "backspaceCommand" -> BackspaceCommand
    | "typeCommand" -> TypeCommand(o?text)
    | "previousRecommendation" -> PreviousRecommendation
    | "nextRecommendation" -> NextRecommendation
    | "setRecommendation" -> SetRecommendation(o?index)
    | "copyNode" ->
        CopyNode(match o?source with
                 | "current" -> CurrentNode | "marked" -> MarkedNode
                 | s -> failwith $"deserializeCommandEvent: unknown source '{s}'")
    | "toggleAltMenu" -> ToggleAltMenu(o?value)
    | k -> failwith $"deserializeCommandEvent: unexpected kind '{k}'"

  let deserializeDocumentEvent o : DocumentEvent =
    match o?kind with
    | "undoLastEdit" -> UndoLastEdit
    | "evaluate" -> Evaluate(o?all)
    | "mergeEdits" -> MergeEdits(editsFromJson o?edits)
    | "setEditIndex" -> SetEditIndex(o?index)
    | "moveEditIndex" -> MoveEditIndex(o?offset)
    | "forkHistory" -> ForkHistory
    | "mergeHistory" -> MergeHistory
    | "unevaluate" -> Unevaluate
    | k -> failwith $"deserializeDocumentEvent: unexpected kind '{k}'"

  let deserializeAppEvent (o:obj) : ApplicationEvent =
    match o?kind with
    | "view" -> ViewEvent(deserializeViewEvent o?event)
    | "history" -> HistoryEvent(deserializeHistoryEvent o?event)
    | "command" -> CommandEvent(deserializeCommandEvent o?event)
    | "document" -> DocumentEvent(deserializeDocumentEvent o?event)
    | "enterCommand" -> EnterCommand
    | k -> failwith $"deserializeAppEvent: unexpected kind '{k}'"

  let deserializeAppEvents (o:obj) : ApplicationEvent [] =
    unbox<obj[]> o |> Array.map deserializeAppEvent

// --------------------------------------------------------------------------------------
// Initial state and global handlers
// --------------------------------------------------------------------------------------

module Loader = 

  let fromOperationsList ops = 
    let init = rcd "div"
    { DocumentState = { Initial = init; DocumentEdits = ops; DisplayEdits = []; 
        EvaluatedEdits = []; DisplayEditIndex = (List.length ops) - 1; ForkedFrom = None;
        CurrentDocument = init; FinalDocument = init; FinalHash = 0 } |> updateDocument
      ViewState = { CursorLocation = [], Before; CursorSelector = []; ProvenanceSelectors = [];
        GeneralizedStructuralSelector = []; ViewSourceSelector = None }
      CommandState = { AltMenuDisplay = false; Command = ""; CopySource = None;   
        SelectedRecommendation = -1; KnownRecommendations = []; Recommendations = [] }
      HistoryState = { HighlightedSelector = None; FullList = false;
        SelectedEdits = Set.empty; Display = true }
      DemoState = { Demos = None; Data = Map.empty }
    }

  open Browser.XMLHttpRequest

  let asyncRequest file = 
    Async.FromContinuations(fun (cont, econt, ccont) -> 
      let req = XMLHttpRequest.Create()
      req.addEventListener("load", fun _ -> cont req.responseText)
      req.``open``("GET", file)
      req.send())

  let readJsonOps json = 
    List.collect (Represent.unrepresent >> List.map fst) (Serializer.nodesFromJsonString json) 
  
  let readJson json = 
    readJsonOps json |> fromOperationsList

  let startWithHandler op = Async.StartImmediate <| async {
    try do! op
    with e -> Browser.Dom.console.error(e) }

  let pbdCore = opsCore @ pbdAddInput

  let readPrimitive (s:string) = 
    match System.Double.TryParse(s) with 
    | true, n -> Number(n)
    | _ -> String(s)

  let readCsv (s:string) = 
    let lines = s.Replace("\r", "").Split('\n')
    let cols = lines.[0].Split(',')
    let rows = lines.[1..] |> Seq.map (fun l ->
      let data = l.Split(',') |> Array.map (fun s -> 
        Record("td", OrdList.ofList [ "value", Primitive(readPrimitive s) ]))
      let fields = Seq.zip cols data |> List.ofSeq |> OrdList.ofList
      Record("tr", fields) ) |> List.ofSeq
    List("table", OrdList.ofList (List.mapi (fun i v -> string i, v) rows))

  let readCsvWithHeading (s:string) = 
    let lines = s.Replace("\r", "").Split('\n')
    let cols = lines.[0].Split(',')
    let rows = lines.[1..] |> Seq.map (fun l ->
      let data = l.Split(',') |> Array.map (fun s -> 
        Record("td", OrdList.ofList [ "value", Primitive(readPrimitive s) ]))
      let fields = Seq.zip cols data |> List.ofSeq |> OrdList.ofList
      Record("tr", fields) ) |> List.ofSeq
    let heads = [ for c in cols -> c, Record("th", OrdList.ofList [ "value", Primitive(readPrimitive c) ]) ]
    Record("div", OrdList.ofList [
      "@class", Primitive(String "table-box")
      "table", Record("table", OrdList.ofList [
        "head", Record("thead", OrdList.ofList [ "h", Record("tr", OrdList.ofList heads) ])
        "data", List("tbody", OrdList.ofList (List.mapi (fun i v -> string i, v) rows))
      ])
    ])

  let loadData trigger = async { 
    let data = [ "avia.csv"; "rail.csv" ]
    let! csvs = [ for d in data -> asyncRequest $"/data/{d}" ] |> Async.Parallel
    let dataFiles = Map.ofSeq (Seq.zip data (Seq.map readCsv csvs))

    let demos = [ "hello-base"; "hello-saved"; "todo-base"; "todo-cond"; "todo-hide"; "todo-remove"; "counter-base"; "conf-base"; "conf-add";"conf-table";"conf-rename"; "conf-budget"; "traffic-base"; "traffic-copy"; "traffic-correct" ]
    let! jsons = [ for d in demos -> asyncRequest $"/demos/{d}.json" ] |> Async.Parallel
    match jsons with 
    | [| helloBase; helloSaved; todoBase; todoCond; todoHide; todoRemove; counterBase; confBase; confAdd; confTable; confRename; confBudget; trafficBase; trafficCopy; trafficCorrect |] ->
      let demos = 
        [ 
          "empty", readJson "[]", []
          "traffic", readJson trafficBase, [
            "copy", readJsonOps trafficCopy
            "fix", readJsonOps trafficCorrect
          ]
          //"?t1", fromOperationsList (opsCore @ addSpeakerOps), []
          "hello", readJson helloBase, [
            "saved", readJsonOps helloSaved 
          ]
          "todo", readJson todoBase, [  
            "cond", readJsonOps todoCond
            "hide", readJsonOps todoHide
            "remove", readJsonOps todoRemove 
          ]
          "counter", readJson counterBase, []
          "conf", readJson confBase, [
            "add", readJsonOps confAdd 
            "rename", readJsonOps confRename
            "table", readJsonOps confTable 
            "budget", readJsonOps confBudget
          ]
          "conf2", readJson """[{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","t1"],["node",{"kind":"record","tag":"h1","nodes":[]}]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","t1"]]}],["field","v"],["node","Programming 2025"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","t2"],["node",{"kind":"record","tag":"h2","nodes":[]}],["pred","t1"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","t2"]]}],["field","v"],["node","Speakers"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","speakers"],["node",{"kind":"list","tag":"ul","nodes":[]}],["pred","t2"]]},{"kind":"record","tag":"x-edit-append","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"]]}],["node",{"kind":"record","tag":"li","nodes":[]}],["index","jennings"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","#jennings"]]}],["field","speaker"],["node","Betty Jean Jennings, jennings@rand.com"]]},{"kind":"record","tag":"x-edit-append","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"]]}],["node",{"kind":"record","tag":"li","nodes":[]}],["index","hamilton"],["pred","jennings"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","#hamilton"]]}],["field","speaker"],["node","Margaret Hamilton, hamilton@mit.edu"]]}]""", [
            "table", readJsonOps """[{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","t1"],["node",{"kind":"record","tag":"h1","nodes":[]}]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","t1"]]}],["field","v"],["node","Programming 2025"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","t2"],["node",{"kind":"record","tag":"h2","nodes":[]}],["pred","t1"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","t2"]]}],["field","v"],["node","Speakers"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","speakers"],["node",{"kind":"list","tag":"ul","nodes":[]}],["pred","t2"]]},{"kind":"record","tag":"x-edit-append","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"]]}],["node",{"kind":"record","tag":"li","nodes":[]}],["index","jennings"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","#jennings"]]}],["field","speaker"],["node","Betty Jean Jennings, jennings@rand.com"]]},{"kind":"record","tag":"x-edit-append","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"]]}],["node",{"kind":"record","tag":"li","nodes":[]}],["index","hamilton"],["pred","jennings"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","#hamilton"]]}],["field","speaker"],["node","Margaret Hamilton, hamilton@mit.edu"]]},{"kind":"record","tag":"x-edit-wraprec","nodes":[["tag","body"],["fld","table"],["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"]]}],["refs","update"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"]]}],["field","head"],["node",{"kind":"record","tag":"thead","nodes":[]}],["pred","body"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","head"]]}],["field","r"],["node",{"kind":"record","tag":"tr","nodes":[]}]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","head"],["2","r"]]}],["field","name"],["node",{"kind":"record","tag":"td","nodes":[]}]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","head"],["2","r"]]}],["field","email"],["node",{"kind":"record","tag":"td","nodes":[]}],["pred","name"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","head"],["2","r"],["3","name"]]}],["field","v"],["node","Name"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","head"],["2","r"],["3","email"]]}],["field","v"],["node","Email"]]},{"kind":"record","tag":"x-edit-updatetag","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"]]}],["new","tbody"]]},{"kind":"record","tag":"x-edit-wraprec","nodes":[["tag","name"],["fld","tr"],["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"]]}],["refs","update"]]},{"kind":"record","tag":"x-edit-renamefld","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"],["3","name"]]}],["old","speaker"],["new","value"],["refs","update"]]},{"kind":"record","tag":"x-edit-updatetag","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"],["3","name"]]}],["new","td"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"]]}],["field","email"],["node",{"kind":"record","tag":"td","nodes":[]}],["pred","name"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"],["3","email"]]}],["field","value"],["node",""]]},{"kind":"record","tag":"x-edit-copy","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"],["3","email"],["4","value"]]}],["source",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"],["3","name"],["4","value"]]}],["refs","update"]]},{"kind":"record","tag":"x-edit-primitive","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"],["3","name"],["4","value"]]}],["op","before-comma"]]},{"kind":"record","tag":"x-edit-primitive","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"],["3","email"],["4","value"]]}],["op","after-comma"]]}]"""
            "budget", readJsonOps """[{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","t1"],["node",{"kind":"record","tag":"h1","nodes":[]}]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","t1"]]}],["field","v"],["node","Programming 2025"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","t2"],["node",{"kind":"record","tag":"h2","nodes":[]}],["pred","t1"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","t2"]]}],["field","v"],["node","Speakers"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","speakers"],["node",{"kind":"list","tag":"ul","nodes":[]}],["pred","t2"]]},{"kind":"record","tag":"x-edit-append","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"]]}],["node",{"kind":"record","tag":"li","nodes":[]}],["index","jennings"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","#jennings"]]}],["field","speaker"],["node","Betty Jean Jennings, jennings@rand.com"]]},{"kind":"record","tag":"x-edit-append","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"]]}],["node",{"kind":"record","tag":"li","nodes":[]}],["index","hamilton"],["pred","jennings"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","#hamilton"]]}],["field","speaker"],["node","Margaret Hamilton, hamilton@mit.edu"]]},{"kind":"record","tag":"x-edit-append","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"]]}],["node",{"kind":"record","tag":"li","nodes":[]}],["index","goldberg"],["pred","hamilton"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","#goldberg"]]}],["field","speaker"],["node","Adele Goldberg, goldberg@xerox.com"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","t3"],["node",{"kind":"record","tag":"h2","nodes":[]}],["pred","speakers"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","t3"]]}],["field","v"],["node","Budget"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","budget"],["node",{"kind":"record","tag":"ul","nodes":[]}],["pred","t3"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","budget"]]}],["field","travel"],["node",{"kind":"record","tag":"li","nodes":[]}]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","budget"],["1","travel"]]}],["field","lbl"],["node","Travel per speaker: "]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","budget"],["1","travel"]]}],["field","value"],["node",1500],["pred","lbl"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","budget"]]}],["field","count"],["node",{"kind":"record","tag":"li","nodes":[]}],["pred","travel"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","budget"],["1","count"]]}],["field","lbl"],["node","Number of speakers: "]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","budget"],["1","count"]]}],["field","value"],["node",{"kind":"record","tag":"x-formula","nodes":[]}],["pred","lbl"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","budget"],["1","count"],["2","value"]]}],["field","op"],["node",{"kind":"reference","refkind":"absolute","selectors":["$builtins","count"]}]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","budget"],["1","count"],["2","value"]]}],["field","arg"],["node",{"kind":"reference","refkind":"absolute","selectors":["speakers"]}],["pred","op"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","budget"]]}],["field","total"],["node",{"kind":"record","tag":"li","nodes":[]}],["pred","count"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","budget"],["1","total"]]}],["field","lbl"],["node","Total costs: "]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","budget"],["1","total"]]}],["field","value"],["node",{"kind":"record","tag":"x-formula","nodes":[]}],["pred","lbl"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","budget"],["1","total"],["2","value"]]}],["field","op"],["node",{"kind":"reference","refkind":"absolute","selectors":["$builtins","mul"]}]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","budget"],["1","total"],["2","value"]]}],["field","left"],["node",{"kind":"reference","refkind":"absolute","selectors":["budget","count","value"]}],["pred","op"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","budget"],["1","total"],["2","value"]]}],["field","right"],["node",{"kind":"reference","refkind":"absolute","selectors":["budget","travel","value"]}],["pred","left"]]}]"""
          ]
          "wg", readJson """[{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","flag"],["node",{"kind":"record","tag":"div","nodes":[]}]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","flag"]]}],["field","@style"],["node","background:red;width:100px;height:100px;position:relative;"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","flag"]]}],["field","c1"],["node",{"kind":"record","tag":"div","nodes":[]}],["pred","@style"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","flag"]]}],["field","c2"],["node",{"kind":"record","tag":"div","nodes":[]}],["pred","c1"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","flag"],["1","c1"]]}],["field","@style"],["node","width:20px;height:60px;left:40px;top:20px;background:white;position:absolute;"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","flag"],["1","c2"]]}],["field","@style"],["node","background:white;left:20px;top:40px;width:60px;height:20px;position:absolute;"]]}]""", []
          "ee1", readJson """[{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","t1"],["node",{"kind":"record","tag":"h1","nodes":[]}]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","t1"]]}],["field","v"],["node","Programming conference"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","t2"],["node",{"kind":"record","tag":"h2","nodes":[]}],["pred","t1"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","t2"]]}],["field","v"],["node","Speakers"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","speakers"],["node",{"kind":"list","tag":"ul","nodes":[]}],["pred","t2"]]},{"kind":"record","tag":"x-edit-append","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"]]}],["node",{"kind":"record","tag":"li","nodes":[]}],["index","jennings"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","#jennings"]]}],["field","details"],["node","Betty Jean Jennings, jennings@rand.com"]]},{"kind":"record","tag":"x-edit-append","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"]]}],["node",{"kind":"record","tag":"li","nodes":[]}],["index","hamilton"],["pred","jennings"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","#hamilton"]]}],["field","details"],["node","Margaret Hamilton, hamilton@mit.edu"]]}]""", []
          "ee", readJson """[{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","t1"],["node",{"kind":"record","tag":"h1","nodes":[]}]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","t1"]]}],["field","v"],["node","Programming conference"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","t2"],["node",{"kind":"record","tag":"h2","nodes":[]}],["pred","t1"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","t2"]]}],["field","v"],["node","Speakers"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[]}],["field","speakers"],["node",{"kind":"list","tag":"ul","nodes":[]}],["pred","t2"]]},{"kind":"record","tag":"x-edit-append","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"]]}],["node",{"kind":"record","tag":"li","nodes":[]}],["index","jennings"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","#jennings"]]}],["field","details"],["node","Betty Jean Jennings, jennings@rand.com"]]},{"kind":"record","tag":"x-edit-append","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"]]}],["node",{"kind":"record","tag":"li","nodes":[]}],["index","hamilton"],["pred","jennings"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","#hamilton"]]}],["field","details"],["node","Margaret Hamilton, hamilton@mit.edu"]]},{"kind":"record","tag":"x-edit-wraprec","nodes":[["tag","body"],["fld","table"],["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"]]}],["refs","keep"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"]]}],["field","h"],["node",{"kind":"record","tag":"thead","nodes":[]}],["pred","body"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","h"]]}],["field","r"],["node",{"kind":"record","tag":"tr","nodes":[]}]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","h"],["2","r"]]}],["field","tn"],["node",{"kind":"record","tag":"td","nodes":[]}]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","h"],["2","r"],["3","tn"]]}],["field","v"],["node","Name"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","h"],["2","r"]]}],["field","te"],["node",{"kind":"record","tag":"td","nodes":[]}],["pred","tn"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","h"],["2","r"],["3","te"]]}],["field","v"],["node","Email"]]},{"kind":"record","tag":"x-edit-updatetag","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"]]}],["new","tbody"]]},{"kind":"record","tag":"x-edit-updatetag","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"]]}],["new","tr"]]},{"kind":"record","tag":"x-edit-wraprec","nodes":[["tag","value"],["fld","td"],["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"],["3","details"]]}],["refs","update"]]},{"kind":"record","tag":"x-edit-renamefld","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"]]}],["old","details"],["new","name"],["refs","update"]]},{"kind":"record","tag":"x-edit-add","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"]]}],["field","email"],["node",{"kind":"record","tag":"td","nodes":[]}],["pred","name"]]},{"kind":"record","tag":"x-edit-copy","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"],["3","email"]]}],["source",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"],["3","name"]]}],["refs","update"]]},{"kind":"record","tag":"x-edit-primitive","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"],["3","name"],["4","value"]]}],["op","before-comma"]]},{"kind":"record","tag":"x-edit-primitive","nodes":[["target",{"kind":"list","tag":"x-selectors","nodes":[["0","speakers"],["1","body"],["2","*"],["3","email"],["4","value"]]}],["op","after-comma"]]}]""", []
        ]
      //let _, cntr, _ = demos.[4]
      //trigger (ResetState(cntr))
      // TESTING: 
      trigger (DemoEvent(LoadDemos(demos, dataFiles)))
    | _ -> failwith "wrong number of demos" }
  
  let setupHandlers trigger getState = 
    Browser.Dom.window.onkeypress <- fun e -> 
      let targetNotText = 
        (unbox<Browser.Types.HTMLElement> e.target).tagName <> "INPUT" ||
        (unbox<Browser.Types.HTMLInputElement> e.target).``type`` <> "text"
      if targetNotText then
        e.preventDefault();
        trigger(CommandEvent(TypeCommand e.key))

    Browser.Dom.window.onkeyup <- fun e -> 
      let state = getState()
      if e.key = "Alt" && state.CommandState.AltMenuDisplay then
        e.preventDefault(); trigger(CommandEvent(ToggleAltMenu false))

    Browser.Dom.window.onkeydown <- fun e -> 
      let state = getState()
      let targetNotText = 
        (unbox<Browser.Types.HTMLElement> e.target).tagName <> "INPUT" ||
        (unbox<Browser.Types.HTMLInputElement> e.target).``type`` <> "text"

      if e.ctrlKey then
        if e.key = "ArrowUp" && e.shiftKey then e.preventDefault(); trigger(HistoryEvent(ExtendSelection +1))
        if e.key = "ArrowDown" && e.shiftKey then e.preventDefault(); trigger(HistoryEvent(ExtendSelection -1))
        if e.key = "ArrowUp" then e.preventDefault(); trigger(DocumentEvent(MoveEditIndex +1))
        if e.key = "ArrowDown" then e.preventDefault(); trigger(DocumentEvent(MoveEditIndex -1))
      else
        if e.key = "Escape" then e.preventDefault(); trigger(CommandEvent(CancelCommand))
        if e.key = "Backspace" && targetNotText then e.preventDefault(); trigger(CommandEvent(BackspaceCommand))
        if e.key = "Enter" && targetNotText  then e.preventDefault(); trigger(EnterCommand)
        if e.key = "ArrowRight" && targetNotText then e.preventDefault(); trigger(ViewEvent(MoveCursor Forward))
        if e.key = "ArrowLeft" && targetNotText then e.preventDefault(); trigger(ViewEvent(MoveCursor Backward))
        if e.key = "ArrowUp" then 
          if state.CommandState.Command = "" then e.preventDefault(); trigger(ViewEvent(MoveCursor Previous))
          else e.preventDefault(); trigger(CommandEvent(PreviousRecommendation))
        if e.key = "ArrowDown" then 
          if state.CommandState.Command = "" then e.preventDefault(); trigger(ViewEvent(MoveCursor Next))
          else e.preventDefault(); trigger(CommandEvent(NextRecommendation))

        let altHints () = 
          Browser.Dom.document.getElementsByClassName("alt-hints").length = 0 ||
          (Browser.Dom.document.getElementsByClassName("alt-hints").[0] :?> Browser.Types.HTMLInputElement).``checked``
        if e.key = "Alt" && altHints () && not state.CommandState.AltMenuDisplay then
          e.preventDefault(); trigger(CommandEvent(ToggleAltMenu true))

        for sc in Shortcuts.shortcuts do
          if e.altKey && e.key = sc.Key then 
            e.preventDefault()
            for evt in sc.Events do trigger(evt)

  let start () =
    let events = ResizeArray<obj>() 
    let logEvent e = 
      let ejs = EventLogger.serializeAppEvent e
      events.Add(ejs)
      Browser.Dom.document.getElementById("serialized-commands").innerText <- Fable.Core.JS.JSON.stringify(events)
      Log.log "cmd" (sprintf "%A" ejs) 
      e

    let initial = fromOperationsList []
    let trigger, _, getState = 
      createVirtualDomApp "out" initial 
        (fun trigger -> render "out" (logEvent >> trigger)) 
        (fun state trigger -> update state (logEvent >> trigger))
    loadData trigger |> startWithHandler
    setupHandlers (logEvent >> trigger) getState


