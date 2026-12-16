import Lean.Replay

open Lean

/-- Report the complete import DAG, and follow the expressions stored in the
kernel (including the bodies of opaque constants). No parser or tactics from
the object files are loaded. -/
def inspect (outDir : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `QSR.Integration.conjectureA
  let e ← importModules #[{module := `Witness197}] {} 0 (loadExts := false)
  let some (.thmInfo t) := e.toKernelEnv.find? root | throw (IO.userError "theorem missing")
  unless t.type == .const `QSR.Target.ConjectureA [] && t.levelParams.isEmpty do
    throw (IO.userError "wrong conclusion or extra parameter")
  IO.println s!"{root} : {t.type} (no binders or parameters)"
  IO.FS.withFile (outDir / "imports.tsv") .write fun file => do
    for n in e.header.moduleNames, md in e.header.moduleData do
      let imports := String.intercalate " " (md.imports.toList.map (fun x => toString x.module))
      file.putStrLn s!"{n}\t{md.constants.size}\t{imports}"
  IO.println s!"imports {e.header.moduleNames.size}"
  let mut visited : Std.HashSet Name := {}
  let mut todo := #[root]
  let mut axioms := #[]
  let mut counts : Std.HashMap Name Nat := {}
  let stream ← IO.FS.Handle.mk (outDir / "dependencies.tsv") .write
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some d := e.toKernelEnv.find? n | throw (IO.userError s!"unknown {n}")
    if d.isUnsafe || d.isPartial then throw (IO.userError s!"unsafe/partial {n}")
    if d matches .axiomInfo _ then
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"forbidden axiom {n}")
      axioms := axioms.push n
    let some idx := e.getModuleIdxFor? n | throw (IO.userError s!"missing provenance {n}")
    let modName := e.header.moduleNames[idx.toNat]!
    counts := counts.insert modName (counts.getD modName 0 + 1)
    let mut uses := 0
    for k in d.getUsedConstantsAsSet do
      if !visited.contains k then todo := todo.push k
      uses := uses + 1
    stream.putStrLn s!"{modName}\t{n}\t{uses}"
  stream.flush
  IO.FS.withFile (outDir / "used.tsv") .write fun file => do
    for n in e.header.moduleNames do
      file.putStrLn s!"{n}\t{counts.getD n 0}"
  IO.println s!"PASS {visited.size} declarations, {counts.size} contributing modules; axioms {axioms}"

def main (args : List String) : IO Unit := do
  let [outDir] := args | throw (IO.userError "expected output directory")
  let job ← IO.asTask (inspect outDir) (prio := .dedicated)
  IO.ofExcept job.get
