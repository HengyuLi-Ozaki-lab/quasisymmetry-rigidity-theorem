import Initial1G
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1

variable {η : K}

section
variable {w c t f : K} {W C T A H : ResidueField O}

theorem quadE (pw : Lift h O 1 w (-(w^2+c)) W A) :
    Lift h O (-w) (w^2) (2*(w^2)*(w^2+c)) (W^2) (-W*(2*W*A)) := by
  convert pw.sq.scale pw.ref.neg using 1
  ring

theorem velE (pw : Lift h O 1 w (-(w^2+c)) W A)
    (pf : Lift h O 1 f (w*f) 0 H) :
    Lift h O (-w) (w*f) (c*(w*f)) 0 (-(W^2)*H) := by
  convert (pw.mul pf).scale pw.ref.neg using 1 <;> ring

theorem auxE (pc : Lift h O 1 c 0 C 0) (pw : Lift h O 1 w (-(w^2+c)) W A)
    (pt : Lift h O 1 t f T 0) (pf : Lift h O 1 f (w*f) 0 H) :
    Lift h O (-w) (c*t+w*f) 0 (C*T) (-(W^2)*H) := by
  convert ((pc.mul pt).add (pw.mul pf)).scale pw.ref.neg using 1 <;> ring
end

section
variable {a c l d n U v : K} {A C L D N Y H : ResidueField O}

noncomputable def gradB {E : Type} [_root_.Field E] (a c l d U : E) := 4*d+12*U-2*a-9*c*l
noncomputable def gradC {E : Type} [_root_.Field E] (c l d U : E) := c*(2*d+4*U-4*c*l)

theorem vec0 (pv : Lift h O η v (c*v) 0 H) :
    Lift h O η (v^2) (2*c*v^2) 0 0 := by
  convert pv.sq using 1 <;> ring

theorem vec1 (co : ConstantsIn O)
    (pa : Lift h O η a 0 A 0) (pc : Lift h O η c 0 C 0) (pl : Lift h O η l 0 L 0)
    (pd : Lift h O η d 0 D 0) (pu : Lift h O η U 0 Y H) (pv : Lift h O η v (c*v) 0 H) :
    Lift h O η (rowL a c l d U*v) (c*(rowL a c l d U*v)) 0 (H*rowL A C L D Y) := by
  unfold rowL
  convert (((Lift.lit h co η 2).mul ((((((Lift.lit h co η 9).neg).mul pd).sub ((Lift.lit h co η 12).mul pu)).add pa).add (((Lift.lit h co η 15).mul pc).mul pl))).mul pv) using 1 <;> ring

theorem vec2 (co : ConstantsIn O)
    (pa : Lift h O η a 0 A 0) (pc : Lift h O η c 0 C 0) (pl : Lift h O η l 0 L 0)
    (pd : Lift h O η d 0 D 0) (pn : Lift h O η n 0 N 0) (pu : Lift h O η U 0 Y H)
    (eq : rowB A C L D N Y=0) :
    Lift h O η (rowB a c l d n U) 0 0 (H*gradB A C L D Y) := by
  have u : Lift h O η (rowB a c l d n U) 0 (rowB A C L D N Y) (H*gradB A C L D Y) := by
    unfold rowB gradB
    convert (((((((((Lift.lit h co η 4).mul pd).mul pu).sub (pd.mul pa)).add (((Lift.lit h co η 2).mul pn).mul pc)).add ((Lift.lit h co η 6).mul (pu.sq))).sub (((Lift.lit h co η 2).mul pu).mul pa)).sub ((((Lift.lit h co η 9).mul pu).mul pc).mul pl)).add ((((Lift.lit h co η 2).mul pa).mul pc).mul pl)) using 1 <;> ring
  rwa [eq] at u

theorem vec3 (co : ConstantsIn O)
    (pc : Lift h O η c 0 C 0) (pl : Lift h O η l 0 L 0)
    (pd : Lift h O η d 0 D 0) (pn : Lift h O η n 0 N 0) (pu : Lift h O η U 0 Y H)
    (eq : rowC C L D N Y=0) :
    Lift h O η (rowC c l d n U) 0 0 (H*gradC C L D Y) := by
  have u : Lift h O η (rowC c l d n U) 0 (rowC C L D N Y) (H*gradC C L D Y) := by
    unfold rowC gradC
    convert (pc.mul ((((((Lift.lit h co η 2).mul pd).mul pu).add (pn.mul pc)).add ((Lift.lit h co η 2).mul (pu.sq))).sub ((((Lift.lit h co η 4).mul pu).mul pc).mul pl))) using 1 <;> ring
  rwa [eq] at u

theorem componentZero (co : ConstantsIn O) {r : Remaining} {T : ℂ} (q : Profile m r T) :
    let p := putConstant co
    let C := p (cst m)
    let l := p (m.lam:ℂ)
    let d := p (moment m r)
    let n := p (offset m r)
    rowB (p (m.a:ℂ)) C l d n (C*p T)=0 ∧ rowC C l d n (C*p T)=0 := by
  let p := putConstant co
  have e := congrArg p q.balance
  have j := congrArg p q.adj0
  simp only [map_mul,map_add,map_sub,map_pow,map_ofNat,map_zero] at e j
  dsimp only [rowB,rowC]
  constructor
  · linear_combination 2*p (cst m)*j-e
  · linear_combination (p (cst m))^2*j
end

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
