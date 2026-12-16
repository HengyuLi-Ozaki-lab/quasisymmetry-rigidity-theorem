import AlgebraW2b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 105000000
set_option maxRecDepth 54000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q E : ResidueField O}

private theorem constW2b (co : ConstantsIn O) (j : ℕ) :
    Pair74 h O η 1 (j:ResidueField O) 0 := by
  simpa only [map_natCast] using (Pair74.cst (h:=h) (η:=η) co (j:ℂ))

theorem differentiateW2b (g : Tangent69 h O (X h)⁻¹)
    (f : FaceW2 h O co v t p c q e)
    (dq : Pair74 h O (X h)⁻¹ 1 q Q) (de : Pair74 h O (X h)⁻¹ 1 e E) :
    rateW2b (putConstant co (m.a:ℂ)) (t*v) p c q e Q E=0 := by
  have num := constW2b (h:=h) (η:=(X h)⁻¹) co
  have a := Pair74.cst (h:=h) (η:=(X h)⁻¹) co (m.a:ℂ)
  have l := (dq.add ((num 3).times (f.dp.times f.dp))).add (negPair74 ((num 2).times f.dp))
  have r := (((de.add (f.dp.times f.dc)).add (negPair74 ((num 2).times f.dc))).add
    ((num 2).times (f.dc.times f.dc)))
  have both := ((a.fixed a).times l).add ((f.dz.times f.dz).times r)
  simp only [Nat.cast_ofNat] at both
  have out := both.zero g (by linear_combination f.row)
  unfold rateW2b
  linear_combination out

theorem regularW2b (g : Tangent69 h O (X h)⁻¹)
    (f : FaceW2 h O co v t p c q e) (mv : c≠p) :
    (putConstant co (m.a:ℂ))^2+(t*v)^2 ≠ 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have a := Pair74.cst (h:=h) (η:=(X h)⁻¹) co (m.a:ℂ)
  intro n
  have w := ((a.fixed a).add (f.dz.times f.dz)).zero g
    (by rw [← pow_two,← pow_two]; exact n)
  have z := mul_ne_zero f.nt f.nv
  apply (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 z)) (sub_ne_zero.mpr mv))
  linear_combination w

variable (h)
def BaseW2b (O : ValuationSubring K) (co : ConstantsIn O)
    (v t p c q e Q E : ResidueField O) : Prop :=
  let a := putConstant co (m.a:ℂ)
  let z := t*v
  ConditionW2 h O co v t p c q e ∧ Pair74 h O (X h)⁻¹ 1 q Q ∧ Pair74 h O (X h)⁻¹ 1 e E ∧
  rateW2b a z p c q e Q E=0 ∧ angleW2b p c q e Q E=0 ∧
  quadraticW2b a z p c q=0 ∧
  (c≠p → a^2+z^2≠0 ∧ a^4*(a^2+z^2)^2 ≠ 0) ∧
  (a^2+z^2 ≠ 0 → c=p → q=0 ∧ e=0 ∧ AllowedW2 a z p c)

def LowerOrderW2b : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v t p c q e Q E : ResidueField O),
    Tangent69 h O (X h)⁻¹ ∧ Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧
    Reduces O (U h) v ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ BaseW2b h O co v t p c q e Q E

theorem lowerW2b (r : Remaining) (motion : MotionW2 h r) : LowerOrderW2b h := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,dq,de,hh,gg,fix⟩ := motion
  letI : CharZero (ResidueField O) := co.characteristic
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nz := mul_ne_zero f.1.nt f.1.nv
  have dp := differentiateW2b g f.1 dq de
  have rp : radialW2b (putConstant co (m.a:ℂ)) (t*v) p c q e=0 := by
    unfold radialW2b
    rw [add_comm]
    exact f.1.row
  obtain ⟨j,_,poly⟩ := eliminateW2b na nz rp dp hh gg
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,ind,f,dq,de,dp,j,poly,?_,fix⟩
  intro mv
  have reg := regularW2b g f.1 mv
  exact ⟨reg,mul_ne_zero (pow_ne_zero 4 na) (pow_ne_zero 2 reg)⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_lowerW2b (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ LowerOrderW2b h := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,s⟩ := witness_motionW2 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,lowerW2b h r s⟩

end QSR.Integration
