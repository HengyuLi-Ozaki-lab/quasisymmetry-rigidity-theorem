import JointCases156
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

def CommonT1 (h : Ready u m) : Prop :=
  ∀ (O : ValuationSubring K) (R : ResidueField O), MovingW0j h O (X h)⁻¹ R → X h/k h∈O →
    GainsN1s h O ∧ ∀ (co : ConstantsIn O) (w : ResidueField O), Reduces O (W h) w →
      2*w^2+putConstant co ((m.a:ℂ)*(m.b:ℂ))=0

def TangentT1 (h : Ready u m) (O : ValuationSubring K) : Prop :=
  X h∈O ∧ Reduces O (X h/k h) 0 ∧ LogW1e h O 1 ∧
  ∀ z∈intrinsic h, ∀ n : ℕ, (z∈O → δ^[n] z∈O) ∧
    (Reduces O z 0 → Reduces O (δ^[n] z) 0)

theorem stableT1 (log : LogW1e h O 1) {z : K} (mz : z∈intrinsic h) (n : ℕ) :
    (z∈O → δ^[n] z∈O) ∧ (Reduces O z 0 → Reduces O (δ^[n] z) 0) := by
  induction n with
  | zero => exact ⟨id,id⟩
  | succ n ih =>
    have mem (j : ℕ) : δ^[j] z∈intrinsic h := by
      induction j with
      | zero => exact mz
      | succ j a => rw [Function.iterate_succ_apply']; exact intrinsic_stable h _ a
    have t := log _ (mem n)
    rw [one_mul] at t
    have eq : δ^[n] z * (δ (δ^[n] z)/δ^[n] z) = δ (δ^[n] z) := by
      by_cases a : δ^[n] z=0
      · rw [a,map_zero,zero_mul]
      exact mul_div_cancel₀ _ a
    rw [Function.iterate_succ_apply',←eq]
    exact ⟨fun a => O.toSubring.mul_mem (ih.1 a) t,fun a => smulW1f (ih.2 a) t⟩

theorem tangentT1 (tw : Transcendental ℂ (W h)) (cur : CurvatureTwo h)
    (pole : PoleW1g h) (prev : EndsW1o h) (common : CommonT1 h)
    (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0) : TangentT1 h O := by
  have int : X h∈O := by
    by_contra bad
    have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
    have mw : W h∈O := base _ (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1)))
    have sm := (prev.2 O base st).1
    obtain ⟨b,eq,_,sz⟩ := pole_inverse bad
    have ti : Reduces O (X h)⁻¹ 0 := ⟨b,eq_inv_of_mul_eq_one_left eq,sz⟩
    have su := sm.mul ti
    rw [←div_eq_mul_inv,zero_mul] at su
    obtain ⟨R,g⟩ := movingW1i h cur.2.2 base st bad su
    have f : ClockW0j h O (X h)⁻¹ R :=
      ⟨co,st,g.te,g.ne,g.me,g.one,g.log,g.still,g.de,g.pos,g.strict⟩
    obtain ⟨w,hw⟩ : ∃ w, Reduces O (W h) w := ⟨_,Reduces.self (⟨_,mw⟩:O)⟩
    have hd := (common O R ⟨f,mw⟩ (prev.1 O base st).2.1).2 co w hw
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    have rel : algebraMap ℂ (ResidueField O) 2*w^2+algebraMap ℂ (ResidueField O) 0*w+
        algebraMap ℂ (ResidueField O) ((m.a:ℂ)*(m.b:ℂ))=0 := by
      rw [map_ofNat,map_zero,zero_mul,add_zero]
      exact hd
    exact (by norm_num : (2:ℂ) ≠ 0) (quadTransN1r (transN1r co tw base hw) rel).1
  have log := (pole O base st (prev.1 O base st).1).1 1 O.one_mem (by rw [one_mul];exact int)
  refine ⟨int,?_,log,fun _ mz n => stableT1 log mz n⟩
  rw [div_eq_inv_mul]
  exact smulW1f st int

end QSR.Integration.Ord.AxisField.Lower
