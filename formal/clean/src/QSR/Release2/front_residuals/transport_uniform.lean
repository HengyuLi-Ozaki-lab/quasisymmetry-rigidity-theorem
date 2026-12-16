import QSR.Release2.front_residuals.transport_jets
import QSR.Release2.front_residuals.velocity_joint

noncomputable section
namespace QSR.FrontResidual
open QSR.RotationVariation QSR.Target QSR.LocalJet QSR.FrontInvariant QSR.FrontCoordinates QSR.FrontPeriodic
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.FrontCutoff QSR.ProjectedTransport
open QSR.FrontGreen QSR.FrontVelocity Set Filter Function
open scoped Topology ContDiff

/-- Pointwise bound on all source terms, including the two genuine radial derivatives of U;
the reconstructed velocity and the derivative of the joint bump remain inside the bound. -/
theorem compact_source_cap {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ}
    {r : ℝ} {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}
    (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {h : ℝ} (hp : 0<h) (b : ℝ) :
    let s₀ := ψ y
    let l₀ := totalPressure p B y
    ∃ M≥0,∀ l∈Icc (l₀-b) (l₀+b),∀ s∈Icc (s₀-b) (s₀+b),∀ t∈Icc (0:ℝ) 1,
      sourceSquares (f.cartesianU dom eq qs l) ((f.data l).vel zero_lt_one).val (labelCut h hp s₀ l₀ l) (s,t)≤M := by
  intro s₀ l₀
  let k := labelCut h hp s₀ l₀
  have sk : ContDiff ℝ ∞ (uncurry k) := (tagBump h hp).contDiff.comp
    ((contDiff_snd.sub contDiff_const).prodMk (contDiff_fst.sub contDiff_const))
  have ds := joint_scalar_deriv sk
  have sj (i : Fin 3) : Joint (fun l => (f.cartesianU dom eq qs l i).val) :=
    f.cb.extendRow_joint f.cr ((f.cartesianRows dom eq qs).U i)
  have jk : Continuous (fun q : Three => jetSquares (f.cartesianU dom eq qs q.1) q.2) :=
    continuous_finset_sum _ fun i _ => (((sj i).continuous.pow 2).add
      ((Joint.dr (sj i)).continuous.pow 2)).add ((Joint.dr (Joint.dr (sj i))).continuous.pow 2)
  have vel := (joint_velocity f.joint).continuous.pow 2
  have lift : Continuous (fun q : Three => (q.1,q.2.1)) := by fun_prop
  have cs : Continuous (fun q : Three => sourceSquares (f.cartesianU dom eq qs q.1)
      ((f.data q.1).vel zero_lt_one).val (k q.1) q.2) :=
    (((sk.continuous.comp lift).pow 2).mul (vel.add jk)).add (((ds.continuous.comp lift).pow 2).mul vel)
  obtain ⟨C,c⟩ := ((isCompact_Icc (a:=l₀-b) (b:=l₀+b)).prod ((isCompact_Icc (a:=s₀-b) (b:=s₀+b)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1)))).exists_bound_of_continuousOn cs.continuousOn
  exact ⟨|C|,abs_nonneg _,fun l hl s hs t ht => (le_abs_self _).trans ((c (l,s,t) ⟨hl,hs,ht⟩).trans (le_abs_self C))⟩

/-- The closed-form construction agrees with the cut physical speed on every point and
with the raw speed in the high-weight zone. These two facts kill its cutoff derivative. -/
theorem high_cut_velocity {χ : ℝ→ℝ} (bd : ∀ s,χ s≤1) {s v w : ℝ}
    (allPoints : w=χ s*v) (high : w=v) : deriv χ s*v=0 := by
  by_cases z : v=0
  · rw [z,mul_zero]
  have hit : χ s=1 := by apply (mul_right_cancel₀ z); simpa only [one_mul] using allPoints.symm.trans high
  have mx : IsLocalMax χ s := Eventually.of_forall (fun x => (bd x).trans_eq hit.symm)
  rw [mx.deriv_eq_zero,zero_mul]

theorem collect_high {g : Fin 3→Smooth} {v e : Smooth} {x : V} {χ : ℝ→ℝ} {s t C : ℝ} (cp : 1≤C)
    {U : Fin 3→Loop 1} {vel : Cyl} (non : 0≤χ s) (bd : ∀ s,χ s≤1)
    (vp : v x=χ s*vel (s,t)) (vr : v x=vel (s,t))
    (jets : jetSquares U (s,t)≤C*∑ i,∑ j : Fin 3,T1SecondOrderNorms.coordinateSquare j (g i).value x) :
    sourceSquares U vel χ (s,t)≤C*physicalMass g v e x := by
  have comm := high_cut_velocity bd vp vr
  have sqc : χ s^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr (bd s)) (show 0≤1+χ s by linarith)]
  have jp : 0≤jetSquares U (s,t) := Finset.sum_nonneg (fun i _ => add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  have small := mul_le_mul_of_nonneg_right sqc jp
  have ee := mul_nonneg (zero_le_one.trans cp) (sq_nonneg (e x))
  have vv := mul_nonneg (sub_nonneg.mpr cp) (sq_nonneg (v x))
  have sp : (χ s)^2*vel (s,t)^2=(v x)^2 := by rw [vp,mul_pow]
  have dz : (deriv χ s)^2*vel (s,t)^2=0 := by rw [←mul_pow,comm];norm_num
  simp only [sourceSquares,mul_add,sp,dz,add_zero]
  rw [←cartesian_mass]
  linarith only [small,jets,ee,vv]

#print axioms compact_source_cap
#print axioms collect_high
end QSR.FrontResidual
