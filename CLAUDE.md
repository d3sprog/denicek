# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Project overview

Denicek is an F# research codebase exploring an **edit-based document model**: documents are trees of `Record` / `List` / `Primitive` / `Reference` nodes, and all state is derived by applying a list of typed edits to an initial node. Three browser front-ends sit on top of this core:

- **Webnicek** (`src/webnicek.fs` → `webnicek.html`) — interactive structured-document editor with edit history, forking, and merging.
- **Datnicek** (`src/datnicek.fs` → `datnicek.html`) — data/notebook app built on the same document + formula model.
- **Essay** (`src/essay.fs` → `essay.html`) — an interactive essay (published at <https://tomasp.net/denicek>) whose seven chapters embed the two real apps and replay recorded interactions.

The F# in `src/` compiles to JavaScript via **Fable 5.0.0** and is bundled by **Vite 8** into `dist/`.

## Commands

```sh
npm install         # also runs `dotnet tool restore` (fable + femto)
npm start           # Fable watch + vite dev server on http://localhost:8080
npm run build       # one-shot Fable compile + vite build into dist/
npm test            # Expecto suite, straight on .NET (no Fable/Vite build)
npm run clean       # `dotnet fable clean` — wipes generated .fs.js next to sources
npx vite preview    # serve the built dist/ (prints its URL); npm start serves sources, not dist/
```

Single test / filter (Expecto): pass CLI args after `--`:
```sh
dotnet run --project tests/tests.fsproj -- --filter-test-list "moveBefore"
dotnet run --project tests/tests.fsproj -- --list-tests
```

`global.json` pins the SDK to `10.0.300` (rollForward latestFeature). The test project targets `net10.0`; the library project (`src/app.fsproj`) targets `netstandard2.0` so it can be consumed by Fable. CI (`.github/workflows/build.yml`) installs .NET 10 + Node 22 and runs `npm ci && npm run build && npm test`. It does not deploy.

`*.fs.js` / `*.fs.js.map` and `dist/` are generated artifacts — do not edit them by hand; the `.fs.js` files live next to their `.fs` source and everything is gitignored.

## Build and deployment

`npm run build` writes a self-contained `dist/` (~1.9 MB): the four HTML entry points, one hashed JS bundle in `dist/assets/`, and verbatim copies of `public/` (`essay/`, `data/`, `demos/`).

`vite.config.js` sets `base: "./"`, so all references inside the built pages are relative and `dist/` can be served from any path. The data loaders match this: `Essay.WebnicekDemos.loadData` / `DatnicekDemos.loadData` request `essay/…` and `data/…` **without** a leading slash — keep it that way or a subdirectory deploy breaks.

For publication on tomasp.net, `dist/essay.html` is renamed to `index.html` at deploy time so the essay is served at the site root. This is why `essay.html` declares `<link rel="canonical" href="https://tomasp.net/denicek">` and the matching `og:url`. The repo's own `index.html` is only a local landing page listing Webnicek and Datnicek.

## Architecture

### Core (used by all apps and the tests)

Compile order matters in F#; the `src/app.fsproj` `<Compile>` order is the dependency order. The conceptual layering:

1. **`src/utils/`**
   - `parsec.fs` — small parser-combinator library (used to parse selectors and transformation arguments).
   - `utils.fs` — shared helpers.
   - `ordlist.fs` — `OrdList<'k,'v>`: an order-preserving keyed list. This is the central collection backing both `Record` and `List` nodes, so changes here ripple everywhere.

2. **`src/doc/`** — the document model (no UI, no Fable-specific code; compiled into the test project as well).
   - `doc.fs` — `Node` (Record / List / Primitive / Reference), `Selector` (`All` / `Index` / `Field` / `DotDot`), reference resolution, prefix/match operations on selector paths, and the `Edit` / `EditKind` types (`RecordAdd`, `RecordDelete`, `RecordRenameField`, `ListAppend`, `ListDelete`, `ListReorder`, `UpdateTag`, `WrapRecord`, `WrapList`, `Copy`, `PrimitiveEdit`). Each structural edit carries a `ReferenceBehaviour` (`KeepReferences` vs `UpdateReferences`) — this distinction is load-bearing across the codebase.
   - `apply.fs` — `apply : Node -> Edit -> Node`, plus the table of named primitive `transformations` (`upper`, `replace`, `take-by`, etc.) used by `PrimitiveEdit`.
   - `merge.fs` — three-way merge of edit histories. `moveAllBefore` / `mergeHistories` are the public surface; they rescope selectors so an edit `e1` recorded against one history is rewritten to apply correctly when reordered before an edit `e2`. `pushEditsThrough` (with `RemoveConflicting`) rebases one branch onto another and drops edits whose dependencies conflict — this is what powers incremental recomputation. `hashEditList` / `takeAfterHash` / `takeUntilHash` address positions in a history by rolling hash. Most of the test suite (`tests/denicek.fs`) targets this file.

3. **`src/eval.fs`** — formulas. A formula is represented in the document as `<x-formula>` containing `<x-reference>` children; evaluation rewrites children to `<x-evaluated>` (with `formula` + `result` subfields) and finally replaces the formula itself. Evaluation is therefore expressed as more edits, not as a separate execution model. `evaluateAllScoped` restricts the search for evaluation sites to part of the document while still applying edits to the whole; `updateEvaluatedEdits` rebases previously evaluated edits onto new document edits.

4. **`src/represent.fs`** — round-trips between `Edit` values and `Node` values (edits-as-data, so edits can themselves live inside documents). Saved interactions and Datnicek's grid transformations both rely on this.

5. **`src/demos.fs`** — tiny DSL shortcuts (`rcd`, `lst`, `ap`, `add`, `wrV`/`wrS`, `cpV`/`cpS`, `!/"/path"`) for constructing nodes, selectors, and edits concisely. **Tests and demo data lean on this heavily; reuse it instead of building `Edit { Kind = ...; Dependencies = []; GroupLabel = "" }` records by hand.**

6. **`src/serializer.fs`** — JSON serialisation of nodes (used for the demo files in `public/demos/`).

7. **`src/matcher.fs`** — pattern matching on nodes (currently mostly commented-out exploratory code).

### Apps (Fable / browser only)

- `src/html.fs` — tiny virtual-DOM-ish helpers and a `Log` module with categorised, colourised `console.log`.
- `src/compost.fs` — minimal charting primitives.
- `src/webnicek.fs` — the document-editing app: state for the document, the edit history panel, cursor/navigation, and forking.
- `src/datnicek.fs` — the notebook app: an `EvaluationContext` with `DataFiles`, a `Type` / `Member` object model with `Invoke`, and `CompletionAction`s that propose edits.
- `src/essay.fs` — the essay driver: `WebDemo` replays recorded application events step by step, and `WebnicekDemos` / `DatnicekDemos` mount real app instances into the essay's demo `<div>`s.
- `src/main.fs` — entry point; dispatches on `document.URL` to `Webnicek.Loader.start ()`, `Datnicek.Loader.start ()`, or `Essay.Loader.start ()`.

Vite's entry points are the four root HTML files (see `rollupOptions.input`); each loads `/src/main.fs.js`, the Fable-emitted output. So `npm start` requires Fable's watcher, which is why the `start` script chains `dotnet fable watch src -s --run vite`.

#### Datnicek's three edit layers

`Datnicek.State` splits the history into three fields, and `updateDocument` rebuilds the document by replaying `SourceEdits @ GridEvaluatedEdits @ EvaluatedEdits`:

- `SourceEdits` — the real program, and the only part that is serialised/saved. Every user action appends to it via `mergeEdits`. Grid transformations live here too, stored *as data* (a `transform` record appended to `/<cell>/edits`), not as applied edits.
- `EvaluatedEdits : Map<cellId, Edit list>` — formula results per code cell. On every source edit these are pushed through the new edits with `RemoveConflicting`, so invalidated results are dropped and the rest are rescoped. Conceptually a branch kept rebased on the head of `SourceEdits`.
- `GridEvaluatedEdits : Map<cellId, Edit list>` — at most one `RecordAdd` per named grid cell, inserting the grid's output table at `/<cell>/<name>`. These are *not* rebased; `updateGridState` recomputes them from scratch (running the stored transforms on a table held outside the document, cached by rolling hash in `GridCellState`).

### Tests

`tests/tests.fsproj` `<Compile Include="../src/...">`s the core files directly (with `<Link>` to keep paths sane) and adds `tests/utils.fs` + `tests/denicek.fs`. The test file is also runnable in F# Interactive — note the `#if INTERACTIVE` block at the top that `#load`s sources and stubs out `Expect.equal`. Test runner is Expecto via `YoloDev.Expecto.TestSdk`; entry point is `tests/main.fs` (`runTestsInAssemblyWithCLIArgs`).

### Static assets

- `index.html`, `webnicek.html`, `datnicek.html`, `essay.html` — the Vite entry points, at the repo root.
- `public/` is copied verbatim into `dist/`:
  - `public/demos/*.json` — serialised initial documents + edit histories used as fixtures by Webnicek.
  - `public/data/` — sample CSV/TSV inputs for Datnicek.
  - `public/essay/` — the essay's fixtures (`*.json`) and figures (`*.png`).
  - `public/index.html` is a stale Fable scaffold page (`<title>Fable</title>`), shadowed at build time by the root `index.html`. Dead weight, not served.
- `experiments/*.fsx`, `src/*.fsx` — scratch scripts, not part of the build.
- `jest.config.js` is vestigial: it points at an `./output` directory that no longer exists, and there is no jest dependency.

#### Essay demo fixtures

Each essay chapter has `<div class="webnicek-demo" data-file="essay/<name>.json">`. Those JSON files are **not** documents — they hold `{ steps, events }`, where `events` are recorded UI events (`typeCommand`, etc.) and each step lists the event groups to replay plus the `before` groups needed to reach its starting state.

A step's name must match the id of the prose `<div>` that describes it: `essay.fs` looks up `DemoId + "-" + groupLabel`, so `<div id="chapter1-normalize">` pairs with the `normalize` step. **Renaming those ids — or the saved-interaction names inside the fixtures — breaks replay silently.** The essay prose uses British spelling, but identifiers and Denicek commands (`@normalize`, `!s add-item`) keep their original spelling.
