import Lean

/- Additional certification with *zero* declarations in the receiving kernel.
The source environment supplies expressions. It is never used for conversion,
type checking, or resolving a failed declaration. In particular the project
and mathlib are not imported by this script. The only operation extending
the receiving environment is Kernel.Environment.addDeclCore. The 0 passed
to it means no heartbeat limit. The kernel regenerates inductives and the
quotient primitives. We explicitly construct the types of the allowed axioms.
This is a second driver using the SAME Lean kernel, not an independent kernel.
-/

open Lean
namespace CheckZero

def signature (name : Name) (ls : List Name) : Option Expr := do
  let imp := fun t b => mkForall .anonymous .implicit t b
  let arr := fun t b => mkForall .anonymous .default t b
  let prop := mkSort .zero
  let var := mkBVar
  if name == `propext && ls.isEmpty then
    return imp prop (imp prop (arr (mkApp2 (mkConst `Iff) (var 1) (var 0))
      (mkApp3 (mkConst `Eq [.succ .zero]) prop (var 2) (var 1))))
  let [l] := ls | none
  let u := Level.param l
  if name == `Classical.choice then
    return imp (mkSort u) (arr (mkApp (mkConst `Nonempty [u]) (var 0)) (var 1))
  if name == `Quot.sound then
    let q := mkApp2 (mkConst `Quot [u]) (var 4) (var 3)
    let mk := mkApp2 (mkConst `Quot.mk [u]) (var 4) (var 3)
    let eqn := mkApp3 (mkConst `Eq [u]) q (mkApp mk (var 2)) (mkApp mk (var 1))
    let rel := arr (var 0) (arr (var 1) prop)
    return imp (mkSort u) (imp rel (imp (var 1) (imp (var 2)
      (arr (mkApp2 (var 2) (var 1) (var 0)) eqn))))
  none

def fetch (src : Kernel.Environment) (n : Name) : IO ConstantInfo := do
  let some d := src.find? n | throw (IO.userError s!"unresolved constant {n}")
  if d.isUnsafe || d.isPartial then throw (IO.userError s!"unsafe or partial {n}")
  return d

/-- Use the principal inductive for constructors, recursors and nested groups. -/
def principal (src : Kernel.Environment) (d : ConstantInfo) : IO Name := do
  match d with
  | .inductInfo i => return i.all.head!
  | .ctorInfo c =>
    let .inductInfo i ← fetch src c.induct | throw (IO.userError s!"parent of {d.name}")
    return i.all.head!
  | .recInfo r => return r.all.head!
  | .quotInfo _ => return `Quot
  | _ => return d.name

def material (src : Kernel.Environment) (d : ConstantInfo) : IO Declaration := do
  match d with
  | .thmInfo t => return .thmDecl t
  | .defnInfo v => return .defnDecl v
  | .opaqueInfo o => return .opaqueDecl o
  | .axiomInfo a =>
    let some ty := signature a.name a.levelParams | throw (IO.userError s!"axiom {a.name}")
    unless ty == a.type do throw (IO.userError s!"wrong axiom type {a.name}: {a.type} vs {ty}")
    return .axiomDecl a
  | .quotInfo _ => return .quotDecl
  | .inductInfo v =>
    let types ← v.all.mapM fun n => do
      let .inductInfo i ← fetch src n | throw (IO.userError s!"bad inductive {n}")
      let ctors ← i.ctors.mapM fun k => do
        let .ctorInfo c ← fetch src k | throw (IO.userError s!"bad constructor {k}")
        return (⟨c.name,c.type⟩ : Constructor)
      return (⟨n,i.type,ctors⟩ : InductiveType)
    return .inductDecl v.levelParams v.numParams types false
  | _ => throw (IO.userError s!"unexpected principal {d.name}")

def dependencies (decl : Declaration) : Array Name := Id.run do
  let inside := match decl with
    | .inductDecl _ _ ts _ => ts.map (fun (i : InductiveType) => i.name)
    | _ => []
  decl.foldExprM (fun refs e => do
    let mut newRefs := refs
    for n in e.getUsedConstants do
      if !inside.contains n then newRefs := newRefs.push n
    return newRefs) (#[] : Array Name)

def run (mod root : Name) (strict : Bool) (save : Option System.FilePath := none) : IO Unit := do
  initSearchPath (← findSysroot)
  let start ← IO.monoMsNow
  let mut dst := (← mkEmptyEnvironment 0).toKernelEnv
  unless dst.constants.toList.isEmpty && dst.header.trustLevel == 0 &&
      dst.header.moduleNames.isEmpty && dst.header.imports.isEmpty && !dst.quotInit do
    throw (IO.userError "nonempty basis")
  IO.println "destination initial constants 0 imports 0 trustLevel 0 quotient false"
  -- A negative control. Rejecting this ill-typed theorem must leave the
  -- destination untouched before we start reconstructing genuine objects.
  let bad : Declaration := .thmDecl {
    name := `CheckZero.negative, levelParams := [], type := mkSort .zero, value := mkSort .zero }
  unless (dst.addDeclCore 0 bad none matches .error _) && dst.constants.toList.isEmpty &&
      (signature `CheckZero.extraneous [`u]).isNone do throw (IO.userError "failed negative control")
  IO.println "PASS rejected invalid theorem and nonstandard axiom signature"
  IO.println s!"source {mod} root {root} strict {strict}"
  (← IO.getStdout).flush
  let src := (← importModules #[{module := mod}] {} 0 (loadExts := false)).toKernelEnv
  let mut steps := 0
  let mut requested : Std.HashSet Name := {}
  let mut active : Std.HashSet Name := {}
  -- Make the literal and quotient primitives available before any terms using
  -- implicit string / natural literals or the built-in quotient constructor.
  let mut stack : Array (Name × Bool) :=
    #[(root,false),(`String,false),(`Quot,false),(`Eq,false),(`Nat,false)]
  while !stack.isEmpty do
    let (n,second) := stack.back!
    stack := stack.pop
    if (dst.find? n).isSome then continue
    requested := requested.insert n
    let info ← fetch src n
    let rep ← principal src info
    if rep != n then
      if second then throw (IO.userError s!"generated declaration {n} missing from {rep}")
      stack := (stack.push (n,true)).push (rep,false)
      continue
    let decl ← material src info
    if !second then
      if active.contains n then throw (IO.userError s!"cyclic declaration {n}")
      active := active.insert n
      stack := stack.push (n,true)
      for k in dependencies decl do
        if (dst.find? k).isNone then stack := stack.push (k,false)
      continue
    active := active.erase n
    -- No environment extensions, named shortcuts or imported proof procedures.
    match dst.addDeclCore 0 decl none with
    | .error e =>
      let msg ← (e.toMessageData {}).toString
      throw (IO.userError s!"kernel rejected {n} after {steps} steps: {msg}")
    | .ok next => dst := next
    steps := steps + 1
    if steps % 500 == 0 || n == root || (info matches .axiomInfo _) then
      IO.println s!"step {steps} {n} elapsed_ms {(← IO.monoMsNow)-start}"
      (← IO.getStdout).flush
  unless active.isEmpty do throw (IO.userError "unfinished stack")
  let h? ← save.mapM fun path => IO.FS.Handle.mk path .write
  let mut count := 0
  let mut axs := #[]
  let mut bodies := 0
  for (n,rechecked) in dst.constants.toList do
    let orig ← fetch src n
    if rechecked.isUnsafe || rechecked.isPartial then throw (IO.userError s!"unsafe result {n}")
    unless rechecked.type == orig.type && rechecked.levelParams == orig.levelParams &&
        rechecked.value? true == orig.value? true do
      throw (IO.userError s!"different type, levels or body for {n}")
    if (rechecked.value? true).isSome then bodies := bodies + 1
    if rechecked matches .axiomInfo _ then
      unless signature n rechecked.levelParams == some rechecked.type do
        throw (IO.userError s!"bad axiom {n}")
      axs := axs.push n
      IO.println s!"axiom {n} : {rechecked.type}"
    if let some h := h? then h.putStrLn (toString n)
    count := count + 1
  if let some h := h? then h.flush
  for n in requested do
    if (dst.find? n).isNone then throw (IO.userError s!"unresolved reference {n}")
  unless dst.header.trustLevel == 0 && dst.header.moduleNames.isEmpty &&
      dst.header.imports.isEmpty && dst.quotInit do throw (IO.userError "destination basis changed")
  IO.println s!"kernel submissions {steps} declarations {count} bodies {bodies} axioms {axs.size} imports 0"
  let some (.thmInfo t) := dst.find? root | throw (IO.userError "root is not a theorem")
  if strict then
    unless root == `QSR.Integration.conjectureA && t.type == .const `QSR.Target.ConjectureA [] &&
        t.levelParams.isEmpty && axs.size == 3 do throw (IO.userError "unexpected root or axioms")
  IO.println s!"PASS from zero {root} : {t.type} elapsed_ms {(← IO.monoMsNow)-start}"

end CheckZero

def main (args : List String) : IO Unit := do
  let job ← IO.asTask (prio := .dedicated) <| match args with
    | [] => CheckZero.run `Witness197 `QSR.Integration.conjectureA true
    | ["save", path] => CheckZero.run `Witness197 `QSR.Integration.conjectureA true (some path)
    | [mod, root] => CheckZero.run mod.toName root.toName false
    | _ => throw (IO.userError "expected no arguments or a probe module and theorem")
  IO.ofExcept job.get
