import QSR.Release2.front_coupling.marked_generator

/-! A positive return time and the physical generator orbit on the marked front. -/
noncomputable section
namespace QSR.FrontMark
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.CommutingFlows Set Filter Metric Matrix MeasureTheory
open scoped Topology ContDiff NNReal Interval
open private rotate_zero from QSR.Release2.front_coupling.marked_rotation

private theorem same_retimed_orbit {c : ℝ→ℝ} {U : Field} {L : ℝ≥0} (cc : Continuous c)
    (lip : LipschitzWith L U) {f g : ℝ→V}
    (df : ∀ t, HasDerivAt f (c t • U (f t)) t)
    (dg : ∀ t, HasDerivAt g (c t • U (g t)) t) (eq0 : f 0=g 0) : f=g := by
  let S := {t | f t=g t}
  have closed : IsClosed S := isClosed_eq (continuous_iff_continuousAt.mpr fun t => (df t).continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt)
  have opened : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    let M : ℝ≥0 := ‖c r‖₊+1
    have ev : ∀ᶠ t in 𝓝 r, ‖c t‖ < (M:ℝ) :=
      cc.norm.continuousAt.eventually_lt continuousAt_const (by simp [M])
    apply ODE_solution_unique_of_eventually (v:=fun t z => c t • U z) (s:=fun _ => univ) (K:=M*L) ?_
      (Eventually.of_forall fun t => ⟨df t,mem_univ _⟩) (Eventually.of_forall fun t => ⟨dg t,mem_univ _⟩) hr
    filter_upwards [ev] with t ht
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      dist (c t • U x) (c t • U y) = ‖c t‖*dist (U x) (U y) := by
        rw [dist_eq_norm,←smul_sub,norm_smul,dist_eq_norm]
      _ ≤ (M:ℝ)*((L:ℝ)*dist x y) := mul_le_mul ht.le (lip.dist_le_mul x y) dist_nonneg M.coe_nonneg
      _ = ((M*L:ℝ≥0):ℝ)*dist x y := by rw [NNReal.coe_mul,mul_assoc]
  funext t
  exact (show t∈S from (IsClopen.eq_univ ⟨closed,opened⟩ ⟨0,eq0⟩).symm ▸ mem_univ t)

/-- In original, unscaled generator time there is a smooth integral curve with a
positive period. Its time change over the entire real line is the rigid circle. -/
theorem marked_physical_orbit {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {y : V} (iy : y∈Ω) (pos : 0 < |ψ y-α|) (changes : alongB B y≠0)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0) :
    ∃ (η : ℝ→V) (P : ℝ) (τ : ℝ→ℝ), 0<P ∧ Function.Periodic η P ∧ η 0=y ∧
      (∀ t, η t∈Ω ∧ ψ (η t)=ψ y ∧ HasDerivAt η (u (η t)) t) ∧
      τ 0=0 ∧ (∀ t, HasDerivAt τ (generatorMultiple a o u (rotate a o t y)) t ∧
        generatorMultiple a o u (rotate a o t y)≠0 ∧ η (τ t)=rotate a o t y) := by
  let S := {x∈closure Ω | ψ x=ψ y}
  let γ := fun t => rotate a o t y
  let c := fun t => generatorMultiple a o u (γ t)
  let τ := fun t : ℝ => ∫ r in (0:ℝ)..t, c r
  obtain ⟨cc,cn,vel⟩ := marked_generator_factor dom eq qs ax axisValue iy pos changes covered
  have dτ (t : ℝ) : HasDerivAt τ (c t) t := intervalIntegral.integral_hasDerivAt_right
    (cc.intervalIntegrable 0 t) cc.aestronglyMeasurable.stronglyMeasurableAtFilter cc.continuousAt
  have τ0 : τ 0=0 := by simp [τ]
  have reg : grad ψ y≠0 := fun e => (sub_ne_zero.mp (abs_pos.mp pos)) (axisValue y (subset_closure iy) e)
  obtain ⟨_,ins,_⟩ := tokamak_regular_level_geometry dom qs.flux iy reg
  obtain ⟨_,U,_,_,su,cu,germ,_,F,_,pres⟩ := physical_field_pair_complete dom eq qs iy reg
  obtain ⟨L,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport cu su (by simp)
  let η := fun s => F.atTime s y
  have origin : y∈S := ⟨subset_closure iy,rfl⟩
  have mem (s : ℝ) : η s∈S := pres s origin
  have realvel (s : ℝ) : HasDerivAt η (u (η s)) s := (germ (η s) (mem s)).2.eq_of_nhds ▸ F.velocity y s
  have vγ (t : ℝ) : HasDerivAt γ (c t • U (γ t)) t := by
    have h := vel t
    rw [(germ (γ t) ⟨subset_closure h.1,h.2.1⟩).2.eq_of_nhds]
    exact h.2.2
  have same : γ=η ∘ τ := same_retimed_orbit cc lip vγ
    (fun t => (F.velocity y (τ t)).scomp t (dτ t)) (by simp [γ,η,τ0,rotate_zero,F.zero])
  let R := 2*Real.pi/Real.sqrt (a ⬝ᵥ a)
  obtain ⟨rpos,rper⟩ := turn_period a ax
  have rp : γ R=y := by
    have turn := rper 0
    rw [zero_add] at turn
    simp [γ,rotate,R,turn,tokamakTurn_zero]
  have ret : η (τ R)=y := (congrFun same R).symm.trans rp
  have ne : τ R≠0 := by
    intro e
    obtain ⟨t,_,h⟩ := exists_hasDerivAt_eq_zero rpos
      ((continuous_iff_continuousAt.mpr fun t => (dτ t).continuousAt).continuousOn) (τ0.trans e.symm)
      (fun t _ => dτ t)
    exact cn t h
  have per : Function.Periodic η (τ R) := fun t => (F.add y t (τ R)).symm.trans (congrArg (F.atTime t) ret)
  obtain ⟨P,pp,period⟩ : ∃ P, 0<P ∧ Function.Periodic η P :=
    (lt_or_gt_of_ne ne).elim (fun n => ⟨_,neg_pos.mpr n,per.neg⟩) (fun p => ⟨_,p,per⟩)
  exact ⟨η,P,τ,pp,period,F.zero y,(fun t => ⟨ins (mem t),(mem t).2,realvel t⟩),τ0,
    fun t => ⟨dτ t,cn t,(congrFun same t).symm⟩⟩

#print axioms marked_physical_orbit
end QSR.FrontMark
