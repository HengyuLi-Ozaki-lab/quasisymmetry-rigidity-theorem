import FifthSparseRead
import Order13

/-! Reuse a proof of Good for each syntactically identical subexpression.
The cache is local to this invocation. Its entries are ordinary proof terms. -/
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four Four.Sparse
open Lean Meta Elab Tactic

private structure Quoter where
  env : Expr
  axes : Array Expr
  nz : Array Expr
  names : Array Expr
  facts : Array Expr

private def labels : Array Nat :=
  #[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

private def formatter (c M t u v z e hc hm hu : Expr) : Quoter :=
  let pars := #[c,M,t,u,v,z,e]
  let names := #[v,u,c,M,t] ++
    #[``High.B,``High.b,``High.d,``High.h2,``High.j30,``High.j21,``High.j12,``High.j03,``High.f40,``High.f31,``High.f22,``High.f13,``High.f04].map (fun n => mkApp (mkConst n) z) ++
    #[``Extra.k40,``Extra.k31,``Extra.k22,``Extra.k13,``Extra.k04,``Extra.g50,``Extra.g41,``Extra.g32,``Extra.g23,``Extra.g14,``Extra.g05,``Extra.n3].map (fun n => mkApp (mkConst n) e)
  let ids := #[``var2,``var3,``var5,``var7,``var11,``var13,``var17,``var19,``var23,``var29,``var31,``var37,``var41,``var43,``var47,``var53,``var59,``var61,``var67,``var71,``var73,``var79,``var83,``var89,``var97,``var101,``var103,``var107,``var109,``var113]
  ⟨mkAppN (mkConst ``env5) pars,pars,#[hu,hc,hm],names,ids.map (fun n => mkAppN (mkConst n) pars)⟩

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
      if k = 1 then return (mkConst ``Four.Sparse.unit,mkApp (mkConst ``Four.Sparse.rep1) e)
      return (mkApp2 (mkConst ``Four.Sparse.Mon.mk) (mkNatLit 1) (mkNatLit k),
        mkApp2 (mkConst ``Four.Sparse.repNat) e (mkNatLit (k-1)))
    if let some i ← leaf? s x then
      if 1 ≤ i && i ≤ 3 then
        let a := mkNatLit labels[i]!
        return (mkApp2 (mkConst ``Four.Sparse.Mon.mk) a (mkNatLit 1),
          mkAppN (mkConst ``Four.Sparse.repVar) #[e,a,x,s.facts[i]!,s.nz[i-1]!])
    if x.isAppOf ``HMul.hMul then
      let b := x.appArg!
      let a := x.appFn!.appArg!
      let (i,f) ← denom s n a
      let (j,g) ← denom s n b
      return (mkApp2 (mkConst ``Four.Sparse.combine) i j,mkAppN (mkConst ``Four.Sparse.repMul) #[e,a,b,i,j,f,g])
    if x.isAppOf ``HPow.hPow then
      let a := x.appFn!.appArg!
      let k := mkNatLit (← natVal x.appArg!)
      let (i,f) ← denom s n a
      return (mkApp2 (mkConst ``Four.Sparse.raise) i k,mkAppN (mkConst ``Four.Sparse.repPow) #[e,a,i,f,k])
    throwError "unrecognized nonzero denominator {x}"

private abbrev Terms := Std.HashMap Expr (Expr × Expr)

private def synth (s : Quoter) (cache : IO.Ref Terms) : Nat → Expr → MetaM (Expr × Expr)
  | 0,_ => throwError "expression depth"
  | n+1,x => do
    let x := x.consumeMData
    if let some r := (← cache.get)[x]? then return r
    let r ← (do
      let e := s.env
      if let some k := number? x then
        let i := mkNatLit k
        let f := if k==0 then mkApp (mkConst ``Four.Sparse.zero) e else
          if k==1 then mkApp (mkConst ``Four.Sparse.one) e else mkApp2 (mkConst ``Four.Sparse.good_pos) e i
        return (mkApp (mkConst ``Four.Sparse.pos) i,f)
      if let some i ← leaf? s x then
        let a := mkNatLit labels[i]!
        return (mkApp (mkConst ``Four.Sparse.atom) a,mkAppN (mkConst ``Four.Sparse.named) #[e,a,x,s.facts[i]!])
      if x.isAppOfArity ``Four.Sparse.ev 2 then
        let here := x.appFn!.appArg!.consumeMData
        let pol := x.appArg!
        if here.isAppOfArity ``env5 7 then
          let args := here.getAppArgs
          if number? args[3]! == some 0 && number? args[4]! == some 0 then
            let reduced := mkApp (mkConst ``withoutUV) pol
            return (mkApp (mkConst ``packed) reduced,
              mkApp (mkAppN (mkConst ``good_center) s.axes) pol)
        if ← isDefEq here e then
          return (mkApp (mkConst ``packed) pol,mkApp2 (mkConst ``good_eval) e pol)
        throwError "polynomial uses an unexpected environment {here}"
      if x.isAppOf ``Neg.neg then
        let a := x.appArg!
        let (i,f) ← synth s cache n a
        return (mkApp (mkConst ``Four.Sparse.neg) i,mkAppN (mkConst ``Four.Sparse.Good.neg) #[e,i,a,f])
      if x.isAppOf ``HPow.hPow then
        let a := x.appFn!.appArg!
        let k := mkNatLit (← natVal x.appArg!)
        let (i,f) ← synth s cache n a
        return (mkApp2 (mkConst ``Four.Sparse.power) i k,mkAppN (mkConst ``Four.Sparse.Good.pow) #[e,i,a,f,k])
      if x.isAppOf ``Inv.inv then
        let b := x.appArg!
        let (j,g) ← denom s n b
        return (mkApp2 (mkConst ``Four.Sparse.divide) (mkApp (mkConst ``Four.Sparse.pos) (mkNatLit 1)) j,
          mkAppN (mkConst ``Four.Sparse.repInv) #[e,b,j,g])
      if x.isAppOf ``HDiv.hDiv then
        let b := x.appArg!
        let a := x.appFn!.appArg!
        let (i,f) ← synth s cache n a
        let (j,g) ← denom s n b
        return (mkApp2 (mkConst ``Four.Sparse.divide) i j,mkAppN (mkConst ``Four.Sparse.repDiv) #[e,a,b,i,j,f,g])
      if x.isAppOf ``HMul.hMul || x.isAppOf ``HAdd.hAdd || x.isAppOf ``HSub.hSub then
        let b := x.appArg!
        let a := x.appFn!.appArg!
        let (i,f) ← synth s cache n a
        let (j,g) ← synth s cache n b
        let (op,pr) := if x.isAppOf ``HMul.hMul then (``Four.Sparse.shortProd,``Four.Sparse.Good.shortProd)
          else if x.isAppOf ``HAdd.hAdd then (``Four.Sparse.align,``Four.Sparse.Good.align)
          else (``Four.Sparse.minus,``Four.Sparse.Good.minus)
        return (mkApp2 (mkConst op) i j,mkAppN (mkConst pr) (if x.isAppOf ``HMul.hMul then #[e,i,j,a,b,f,g] else #[e,a,b,i,j,f,g]))
      throwError "unrecognized sparse atom {x}"
    : MetaM (Expr × Expr))
    cache.modify fun t => t.insert x r
    return r

elab "short_nf " c:term:max M:term:max t:term:max u:term:max v:term:max z:term:max e:term:max
    hc:term:max hm:term:max hu:term:max law:term:max n:num : tactic => withMainContext do
  let g ← getMainGoal
  let some (_,x,y) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "expected equality, got {(← g.getType).getAppFn}, {(← g.getType).consumeMData.getAppFn}"
  let arg (st : Syntax) := do instantiateMVars (← elabTerm st none)
  let s := formatter (← arg c) (← arg M) (← arg t) (← arg u) (← arg v) (← arg z) (← arg e)
    (← arg hc) (← arg hm) (← arg hu)
  let law' := mkApp (mkAppN (mkConst ``conic5) s.axes) (← arg law)
  let cache ← IO.mkRef ({} : Terms)
  let (a,p) ← synth s cache 2000 x
  let (b,q) ← synth s cache 2000 y
  let empty ← mkEqRefl (mkApp (mkConst ``List.nil [.zero]) (mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Nat) (mkConst ``Int)))
  let pf := mkAppN (mkConst ``Four.Sparse.sound_lcm) #[s.env,x,y,a,b,law',p,q,mkNatLit n.getNat,empty]
  g.assign pf
  replaceMainGoal []

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
