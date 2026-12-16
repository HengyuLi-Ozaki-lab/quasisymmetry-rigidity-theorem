import HeadPW1j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {R : ResidueField O}

def TestHW1j (h : Ready u m) : Prop :=
  ∀ {O : ValuationSubring K} {η : K} {R : ResidueField O},
    MovingW1i h O η R → ∀ (co : ConstantsIn O) {C : ℂ}, C^2 = -4*(m.a:ℂ)^2 →
    X h/k h ∉ O → offsetW1j h C∈intrinsic h →
    ∀ {z : ResidueField O}, Reduces O (offsetW1j h C/(η*k h^2)) z →
    8*z*(R-1)*(R+4)=putConstant co C*(R-4)

theorem slowW1j (r : Remaining) (rows : FieldRows h r) (test : TestHW1j h)
    (g : MovingW1i h O η R) : X h/k h ∈ O := by
  by_contra bad
  have co : ConstantsIn O := fun z => g.base _ ((FW1g h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨C,sq,mL,tiny⟩ := liftOffsetW1j h g co (ratiosW1i r rows g co) bad
  obtain ⟨z,vz,p⟩ := headPW1j r rows g co sq mL tiny
  have nc : C≠0 := by
    intro e
    rw [e,zero_pow (by decide : 2≠0)] at sq
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr m.a_ne)) sq.symm
  exact stopPW1j g.pos ((map_ne_zero _).mpr nc) p (test g co sq bad mL vz)

def EndsW1j (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (k h)⁻¹ 0 →
    (U h∈O ∧ X h∈O ∧ ¬Reduces O (δ (W h)) 0) ∨
    (U h∉O ∧ X h/U h∈O ∧ ActiveW1i h O) ∨
    (X h∉O ∧ Reduces O (U h) 0 ∧ X h/k h∈O ∧ inc (torsion h)/k h∈O ∧
      ∃ d t, Reduces O (X h/k h) d ∧ Reduces O (inc (torsion h)/k h) t ∧
        1+4*t^2+4*d^2=0 ∧ (t=0 ↔ d^2 = -(1/4)))

theorem endsW1j (r : Remaining) (rows : FieldRows h r)
    (test : TestHW1j h) (e : EndW1i h) : EndsW1j h := by
  intro O base st
  rcases (e _ base st).2 with a | b | ⟨px,_,_,tq,R,g,rest⟩
  · exact .inl a
  · exact .inr (.inl b)
  have bounded := slowW1j r rows test g
  have small : Reduces O (U h) 0 := by
    rcases rest with t | t
    · exact t.1
    exfalso
    apply t.2.1
    rw [div_eq_mul_inv,←inv_pow,sq,←mul_assoc,←div_eq_mul_inv]
    exact O.toSubring.mul_mem bounded (as_member st)
  obtain ⟨d,t,md,mt,f⟩ := tq.1 bounded
  exact .inr (.inr ⟨px,small,bounded,as_member mt,d,t,md,mt,f⟩)

end QSR.Integration.Ord.AxisField.Lower
