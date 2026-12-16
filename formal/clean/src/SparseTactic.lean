import SparseCheck

/-! A proof builder. Every intermediate certificate is justified by the
arithmetic lemmas. The proof of the closed list identity is reflexivity. -/
namespace QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse
open Lean Meta Elab Tactic

private structure Quoter where
  env : Expr
  axes : Array Expr
  nz : Array Expr
  names : Array Expr
  facts : Array Expr

private def labels : Array Nat :=
  #[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

private def formatter (c M t u v z hc hm hu : Expr) : Quoter :=
  let pars := #[c,M,t,u,v,z]
  let names := #[v,u,c,M,t] ++
    #[``High.B,``High.b,``High.d,``High.h2,``High.j30,``High.j21,``High.j12,``High.j03,
      ``High.f40,``High.f31,``High.f22,``High.f13,``High.f04].map (fun n => mkApp (mkConst n) z)
  let ids := #[``v2,``v3,``v5,``v7,``v11,``v13,``v17,``v19,``v23,``v29,``v31,``v37,``v41,
               ``v43,``v47,``v53,``v59,``v61]
  ⟨mkAppN (mkConst ``«variables») pars,pars,#[hu,hc,hm],names,ids.map (fun n => mkAppN (mkConst n) pars)⟩

private def leaf? (s : Quoter) (e : Expr) : MetaM (Option Nat) := do
  for i in [:s.names.size] do
    if e == s.names[i]! then return some i
  return none

private def number? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]!.rawNatLit? else none

private def natVal (e : Expr) : MetaM Nat := do
  if let some n ← getNatValue? e then return n
  throwError "exponent is not a numeral {e}"

private def denom (s : Quoter) : Nat → Expr → MetaM (Expr × Expr)
  | 0,_ => throwError "denominator depth"
  | n+1,x => do
    let x := x.consumeMData
    let e := s.env
    if let some k := number? x then
      if k = 0 then throwError "zero denominator"
      if k = 1 then return (mkConst ``unit,mkApp (mkConst ``rep1) e)
      return (mkApp2 (mkConst ``Mon.mk) (mkNatLit 1) (mkNatLit k),
        mkApp2 (mkConst ``repNat) e (mkNatLit (k-1)))
    if let some i ← leaf? s x then
      if 1 ≤ i && i ≤ 3 then
        let a := mkNatLit labels[i]!
        return (mkApp2 (mkConst ``Mon.mk) a (mkNatLit 1),
          mkAppN (mkConst ``repVar) #[e,a,x,s.facts[i]!,s.nz[i-1]!])
    if x.isAppOf ``HMul.hMul then
      let b := x.appArg!
      let a := x.appFn!.appArg!
      let (i,f) ← denom s n a
      let (j,g) ← denom s n b
      return (mkApp2 (mkConst ``combine) i j,mkAppN (mkConst ``repMul) #[e,a,b,i,j,f,g])
    if x.isAppOf ``HPow.hPow then
      let a := x.appFn!.appArg!
      let k := mkNatLit (← natVal x.appArg!)
      let (i,f) ← denom s n a
      return (mkApp2 (mkConst ``raise) i k,mkAppN (mkConst ``repPow) #[e,a,i,f,k])
    throwError "unrecognized nonzero denominator {x}"

private def synth (s : Quoter) : Nat → Expr → MetaM (Expr × Expr)
  | 0,_ => throwError "expression depth"
  | n+1,x => do
    let x := x.consumeMData
    let e := s.env
    if let some k := number? x then
      let i := mkNatLit k
      let f := if k==0 then mkApp (mkConst ``zero) e else
        if k==1 then mkApp (mkConst ``one) e else mkApp2 (mkConst ``good_pos) e i
      return (mkApp (mkConst ``pos) i,f)
    if let some i ← leaf? s x then
      let a := mkNatLit labels[i]!
      return (mkApp (mkConst ``atom) a,mkAppN (mkConst ``named) #[e,a,x,s.facts[i]!])
    if x.isAppOf ``Neg.neg then
      let a := x.appArg!
      let (i,f) ← synth s n a
      return (mkApp (mkConst ``neg) i,mkAppN (mkConst ``Good.neg) #[e,i,a,f])
    if x.isAppOf ``HPow.hPow then
      let a := x.appFn!.appArg!
      let k := mkNatLit (← natVal x.appArg!)
      let (i,f) ← synth s n a
      return (mkApp2 (mkConst ``power) i k,mkAppN (mkConst ``Good.pow) #[e,i,a,f,k])
    if x.isAppOf ``Inv.inv then
      let b := x.appArg!
      let (j,g) ← denom s n b
      return (mkApp2 (mkConst ``divide) (mkApp (mkConst ``pos) (mkNatLit 1)) j,
        mkAppN (mkConst ``repInv) #[e,b,j,g])
    if x.isAppOf ``HDiv.hDiv then
      let b := x.appArg!
      let a := x.appFn!.appArg!
      let (i,f) ← synth s n a
      let (j,g) ← denom s n b
      return (mkApp2 (mkConst ``divide) i j,mkAppN (mkConst ``repDiv) #[e,a,b,i,j,f,g])
    if x.isAppOf ``HMul.hMul || x.isAppOf ``HAdd.hAdd || x.isAppOf ``HSub.hSub then
      let b := x.appArg!
      let a := x.appFn!.appArg!
      let (i,f) ← synth s n a
      let (j,g) ← synth s n b
      let (op,pr) := if x.isAppOf ``HMul.hMul then (``mul,``Good.mul)
        else if x.isAppOf ``HAdd.hAdd then (``add,``Good.add)
        else (``sub,``Good.sub)
      return (mkApp2 (mkConst op) i j,mkAppN (mkConst pr) #[e,i,j,a,b,f,g])
    throwError "unrecognized sparse atom {x}"

elab "sparse_nf " c:term:max M:term:max t:term:max u:term:max v:term:max z:term:max
    hc:term:max hm:term:max hu:term:max law:term:max n:num : tactic => withMainContext do
  let g ← getMainGoal
  let some (_,x,y) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "expected equality, got {(← g.getType).getAppFn}, {(← g.getType).consumeMData.getAppFn}"
  let arg (st : Syntax) := do instantiateMVars (← elabTerm st none)
  let s := formatter (← arg c) (← arg M) (← arg t) (← arg u) (← arg v) (← arg z)
    (← arg hc) (← arg hm) (← arg hu)
  let law' := mkApp (mkAppN (mkConst ``conic) s.axes) (← arg law)
  let (a,p) ← synth s 2000 x
  let (b,q) ← synth s 2000 y
  let empty ← mkEqRefl (mkApp (mkConst ``List.nil [.zero]) (mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Nat) (mkConst ``Int)))
  let pf := mkAppN (mkConst ``sound) #[s.env,x,y,a,b,law',p,q,mkNatLit n.getNat,empty]
  g.assign pf
  replaceMainGoal []

end QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse
