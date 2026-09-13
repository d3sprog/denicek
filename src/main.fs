module Denicek.App.Main

open Denicek.App
open Browser.Dom

// --------------------------------------------------------------------------------------
// Application state
// --------------------------------------------------------------------------------------

// The essay is the default - when deployed, 'essay.html' is renamed to 'index.html'
// and served from the site root, so it cannot be detected by the file name.
if document.URL.Contains("webnicek.html") then
  Webnicek.Loader.start ()
elif document.URL.Contains("datnicek.html") then
  Datnicek.Loader.start ()
else
  Essay.Loader.start ()