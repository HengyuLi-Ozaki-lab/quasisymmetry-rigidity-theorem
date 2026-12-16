import MainAB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace SmallAB
open FaceZ



def SameScale (h : Ready u m) (O : ValuationSubring K) : Prop :=
  torque h∉O ∧ torque h/k h∈O ∧ k h/torque h∈O

def Tested (h : Ready u m) (r : Remaining) (O : ValuationSubring K) : Prop :=
  LiftAA.Bounded h r O ∧
  (Reduces O (torque h/k h) 0 →
     Required m r ∧ Reduces O (X h - algebraMap ℂ K (slope m r)*W h) 0) ∧
  (¬Required m r → SameScale h O)

theorem tested (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (prev : EndsW1o h) (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (g : LiftAA.Bounded h r O) : Tested h r O := by
  have z := lead r rows tw prev base st g.1.1
  refine ⟨g,z,?_⟩
  intro no
  have bad (p : Reduces O (torque h/k h) 0) : False := no (z p).1
  refine ⟨?_,g.2,?_⟩
  · intro mt
    apply bad
    rw [div_eq_inv_mul]
    exact smulW1f st mt
  by_contra out
  obtain ⟨e,eq,_,v⟩ := pole_inverse out
  have sm : Reduces O (k h/torque h)⁻¹ 0 := ⟨e,eq_inv_of_mul_eq_one_left eq,v⟩
  rw [inv_div] at sm
  exact bad sm

end SmallAB
end QSR.Integration.Ord.AxisField.Lower
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem tangentAB (w : Witness80 1) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
      FieldRows h r ∧ Selected80 h 1 ∧ Transcendental ℂ (W h) ∧
      CurvatureTwo h ∧ EndsW1o h ∧
      (∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (Third.k h)⁻¹ 0 → SmallAB.Tested h r O) ∧
      ∃ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) ∧ Reduces O (Third.k h)⁻¹ 0 ∧ SmallAB.Tested h r O := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,tw,cur,prev,tng,O,base,st,a⟩ := tangentAA w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,mag,qs,sec,rows,sel,tw,cur,prev,
    fun A b c => SmallAB.tested r rows tw prev b c (tng A b c),
    O,base,st,SmallAB.tested r rows tw prev base st a⟩

end QSR.Integration
