import VersoManual
import VersoBlueprint.PreviewManifest
import WPBlueprint.Blueprint

open Verso Doc
open Verso.Genre Manual

def main (args : List String) : IO UInt32 := do
  let result ← Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc WPBlueprint.Blueprint) args
    (extensionImpls := by exact extension_impls%)
  if result == 0 then
    let output : System.FilePath := ((args.dropWhile (· != "--output")).drop 1).headD "_out/site"
    for mode in ["html-multi", "html-single"] do
      let dir := output / mode / "source"
      IO.FS.createDirAll dir
      for name in ["paper.pdf", "paper-v5.pdf", "paper_v5_new.pdf",
          "paper-v5-author-V4-2026-12-01.pdf"] do
        IO.FS.writeBinFile (dir / name) (← IO.FS.readBinFile ((System.FilePath.mk "source") / name))
      let texDir := dir / "arxiv-v5"
      IO.FS.createDirAll texDir
      for entry in ← (System.FilePath.mk "source/arxiv-v5").readDir do
        if entry.path.extension == some "tex" then
          IO.FS.writeBinFile (texDir / entry.fileName) (← IO.FS.readBinFile entry.path)
  return result
