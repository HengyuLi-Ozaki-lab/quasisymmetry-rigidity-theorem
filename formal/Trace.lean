import Lean.Replay

/- A second dependency walk for navigation. The public Inventory walk uses
ConstantInfo.getUsedConstantsAsSet and a stack. Here we request the expression
dependencies on each side separately, and export a breadth first numbering
with *all* reference edges and short paths. No elaborator extensions from the
project are loaded and no name is recovered by a source-text search. -/
open Lean

def collectRefs (ci : ConstantInfo) : Std.HashSet Name := Id.run do
  let mut a := Std.HashSet.ofArray ci.type.getUsedConstants
  if let some value := ci.value? true then
    for n in value.getUsedConstants do a := a.insert n
  match ci with
  | .inductInfo i => for n in i.ctors do a := a.insert n
  | .recInfo r => for n in r.all do a := a.insert n
  | .ctorInfo c => a := a.insert c.name
  | _ => pure ()
  return a

def kindOf (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _ => "thm"
  | .ctorInfo _ => "ctor"
  | .defnInfo _ => "def"
  | .inductInfo _ => "ind"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .recInfo _ => "rec"

def walk (file : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let e ← importModules #[{module := `Witness197}] {} 0 (loadExts := false)
  let root := `QSR.Integration.conjectureA
  let mut order := #[root]
  let mut index : Std.HashMap Name Nat := ({} : Std.HashMap Name Nat).insert root 0
  let mut pos := 0
  let mut total := 0
  let mut extra := 0
  let mut loops := 0
  let h ← IO.FS.Handle.mk file .write
  while pos < order.size do
    let n := order[pos]!
    let some info := e.toKernelEnv.find? n | throw (IO.userError s!"missing {n}")
    let some mid := e.getModuleIdxFor? n | throw (IO.userError s!"no module for {n}")
    let m := e.header.moduleNames[mid.toNat]!
    if info.isUnsafe || info.isPartial then throw (IO.userError s!"unsafe dependency {n}")
    if info matches .axiomInfo _ then
      unless #[`propext,`Classical.choice,`Quot.sound].contains n do
        throw (IO.userError s!"extra axiom {n}")
      IO.println s!"axiom {n}"
    let mut used := #[]
    let ours := collectRefs info
    let library := info.getUsedConstantsAsSet
    let mut size := 0
    for k in library do
      unless ours.contains k do throw (IO.userError s!"missing edge {n} to {k}")
      size := size + 1
    unless size == ours.size do throw (IO.userError s!"extra edge from {n}")
    if ours.contains n then loops := loops + 1
    match info with
    | .ctorInfo _ | .inductInfo _ | .recInfo _ =>
      let raw := Std.HashSet.ofArray info.type.getUsedConstants
      extra := extra + (ours.size - raw.size)
    | _ => pure ()
    for k in ours do
      if let some j := index[k]? then
        used := used.push (toString j)
      else
        let j := order.size
        order := order.push k
        index := index.insert k j
        used := used.push (toString j)
    total := total + used.size
    let edges := String.intercalate " " used.toList
    h.putStrLn s!"{pos}\t{m}\t{kindOf info}\t{n}\t{edges}"
    pos := pos + 1
    if pos % 25000 == 0 then
      IO.println s!"visited {pos} discovered {order.size}"
      (← IO.getStdout).flush
  h.flush
  IO.println s!"PASS identical outgoing sets at {order.size} nodes"
  IO.println s!"edges from expressions {total-extra} extra structural {extra} self edges {loops}"
  IO.println s!"PASS dependency trace {order.size} declarations {total} references"

def main (args : List String) : IO Unit := do
  let [out] := args | throw (IO.userError "usage: path to output TSV")
  let job ← IO.asTask (walk out) (prio := .dedicated)
  IO.ofExcept job.get
