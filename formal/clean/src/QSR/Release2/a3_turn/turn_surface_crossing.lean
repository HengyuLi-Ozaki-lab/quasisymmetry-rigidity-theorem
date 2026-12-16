import QSR.Release2.a3_turn.turn_chart_certificate
import QSR.Release2.a3_turn.turn_coverage
import QSR.Release2.a3_divergence.original_crossing

/-! A single arbitrarily small physical mark suffices for the complete regular
surface. The tolerance is chosen uniformly from the actual field there,
before selecting the mark and transporting it along the generator. -/
noncomputable section
namespace QSR.FrontCramer
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.ProductPhase
open QSR.FrontCarleman QSR.VacuumRank Set Filter Matrix
open scoped ContDiff Topology
open private grad_smooth from QSR.RankNecessity
open private total_smooth positive_strength from QSR.Release2.a3_divergence.physical_cramer

theorem sizeFactor_continuousAt {Ω : Set V} {B : Field} {p ψ : Scalar} (eq : Equilibrium Ω B p)
    (flux : Flux Ω B p ψ) {y : V} (iy : y∈Ω) (ry : grad ψ y≠0) :
    ContinuousAt (sizeFactor B p ψ) y := by
  have sp := smoothAt_of_near eq.smoothP (subset_closure iy)
  have sb := smoothAt_of_near eq.smoothB (subset_closure iy)
  have sf := smoothAt_of_near flux.smoothFlux (subset_closure iy)
  have sg := grad_smooth sf
  have sT := grad_smooth (total_smooth eq iy)
  have dp := (dotCLM.contDiff.contDiffAt.comp y (grad_smooth sp)).clm_apply sg
  have dd := (dotCLM.contDiff.contDiffAt.comp y sg).clm_apply sg
  have slope : ContinuousAt (pressureSlope p ψ) y :=
    dp.continuousAt.div dd.continuousAt (dotProduct_self_eq_zero.not.mpr ry)
  have sh := (data_smooth sb).1.continuousAt
  have pos := positive_strength eq iy
  have su (i : Fin 3) : ContinuousAt (fun x => unitField B x i) y :=
    (contDiffAt_pi.mp sb i).continuousAt.div (Real.continuous_sqrt.continuousAt.comp sh) (Real.sqrt_pos.mpr pos).ne'
  have sn : ContinuousAt (fun x => normSq (unitField B x)) y := by
    simp only [normSq,Fin.sum_univ_three]
    exact (((su 0).pow 2).add ((su 1).pow 2)).add ((su 2).pow 2)
  have st : ContinuousAt (fun x => normSq (grad (totalPressure p B) x)) y := by
    simp only [normSq,Fin.sum_univ_three]
    exact (((contDiffAt_pi.mp sT 0).continuousAt.pow 2).add ((contDiffAt_pi.mp sT 1).continuousAt.pow 2)).add ((contDiffAt_pi.mp sT 2).continuousAt.pow 2)
  exact ((continuousAt_const.mul (slope.div sh pos.ne').abs).mul
    (Real.continuous_sqrt.continuousAt.comp sn)).mul (Real.continuous_sqrt.continuousAt.comp st)

/-- The point and both coefficient values may depend on ε. Every magnetic
trajectory is reached with one mark after choosing ε on the complete level. -/
theorem whole_level_from_small_coefficients {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {y : V} (iy : y∈Ω) (ry : grad ψ y≠0) (a o : V) {σ : ℝ} (sign : σ=1 ∨ σ= -1)
    (marks : ∀ ε>0,∃ x∈{z∈closure Ω | ψ z=ψ y},∃ L M : ℝ,|M|<ε ∧ CoefficientGerm B p ψ L M x)
    (known : ∀ x∈{z∈closure Ω | ψ z=ψ y},∀ᶠ z in 𝓝 x,σ*(ψ z-ψ y)<0 →
      variation (K a o) B z=0 ∧ act (K a o) ψ z=0) :
    ∀ x∈closure Ω,ψ x=ψ y → {z : V | variation (K a o) B z=0 ∧ act (K a o) ψ z=0}∈𝓝 x := by
  let S := {z∈closure Ω | ψ z=ψ y}
  obtain ⟨compact,inside,regular⟩ := tokamak_regular_level_geometry dom qs.flux iy ry
  have cont : ContinuousOn (sizeFactor B p ψ) S := fun x hx =>
    (sizeFactor_continuousAt he qs.flux (inside hx) (regular x hx)).continuousWithinAt
  obtain ⟨D,bd⟩ := compact.exists_bound_of_continuousOn cont
  let H := max D 0+1
  have hp : 0<H := by dsimp [H]; positivity
  obtain ⟨w,hw,L,M,small,mark⟩ := marks H⁻¹ (inv_pos.mpr hp)
  have transfer := whole_level_from_mark dom he qs (inside hw) (regular w hw) a o (fun k hk move => by
    have sk : k∈S := ⟨hk.1,hk.2.trans hw.2⟩
    obtain ⟨l,m,_,mv,germs⟩ := move L M mark
    have le : sizeFactor B p ψ k≤H := (le_abs_self _).trans
      ((bd k sk).trans (by change D≤ max D 0+1; linarith [le_max_left D 0]))
    have tiny : sizeFactor B p ψ k*|m k|<1 := by
      rw [mv]
      exact (mul_le_mul_of_nonneg_right le (abs_nonneg M)).trans_lt
        ((mul_lt_mul_of_pos_left small hp).trans_eq (mul_inv_cancel₀ hp.ne'))
    exact good_point_crossing dom he qs (inside sk) (regular k sk) ⟨l,m,germs,tiny⟩ a o sign
      (by simpa only [sk.2] using known k sk))
  exact fun x hx xy => transfer x hx (xy.trans hw.2.symm)

open QSR.TurnChart

/-- Direct chart output: the witnesses from the compact arc determine both
coefficient values, with the physical radial coordinate placing them on S. -/
theorem marks_of_chart_certificates {Ω : Set V} {B : Field} {p ψ θ : Scalar} {y : V}
    {O : Set V} (sub : O⊆Ω) {a b : ℝ}
    (cert : ∀ ε>0, ∃ t∈Ioo a b,∃ x∈O,coords ψ θ (ψ y) x=(0,t) ∧
      ∃ l m : Scalar, |m x|<ε ∧
        ∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ l z ∧ ContDiffAt ℝ ∞ m z ∧ CramerAt B p ψ l m z) :
    ∀ ε>0,∃ x∈{z∈closure Ω | ψ z=ψ y},∃ L M : ℝ,|M|<ε ∧ CoefficientGerm B p ψ L M x := by
  intro ε ep
  obtain ⟨t,_,x,hx,xu,l,m,small,germs⟩ := cert ε ep
  have level : ψ x-ψ y=0 := congrArg Prod.fst xu
  exact ⟨x,⟨subset_closure (sub hx),sub_eq_zero.mp level⟩,l x,m x,small,l,m,rfl,rfl,germs⟩

/-- Finite angular turn on a quotient chart gives bilateral symmetry at
every point of the closed regular level, with no supplied propagation constants. -/
theorem whole_level_from_finite_jet_chart {Ω : Set V} {B u : Field} {p ψ θ : Scalar}
    (dom : Domain Ω) (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {y : V} (iy : y∈Ω) (ry : grad ψ y≠0) (a o : V) {σ : ℝ} (sign : σ=1 ∨ σ= -1)
    {T q v : Plane→ℝ} {O : Set V} (chart : Presentation B p ψ θ (ψ y) T q O) (sub : O⊆Ω)
    {r : ℝ} (rp : 0<r) {I : Set ℝ} (op : IsOpen I)
    (image : Set.MapsTo (coords ψ θ (ψ y)) O (strip r I))
    (onto : Set.SurjOn (coords ψ θ (ψ y)) O (strip r I))
    (sv : ∀ w∈strip r I,ContDiffAt ℝ ∞ v w)
    (speed : ∀ x∈O,act (eField B) θ x=v (coords ψ θ (ψ y) x))
    (j : ℕ) {θ₀ : ℝ} (anchor : θ₀∈I) (flat : ∀ k<j,∀ t∈I,radialJet k T t=radialJet k T θ₀)
    {a₀ b₀ : ℝ} (arcPos : a₀<b₀) (arc : Icc a₀ b₀⊆I)
    (turn : deriv (radialJet j T) a₀=0) (survives : deriv (radialJet j T) b₀≠0)
    (nz : ∀ t∈Icc a₀ b₀,v (0,t)≠0 ∧ radialD T (0,t)≠0)
    (known : ∀ x∈{z∈closure Ω | ψ z=ψ y},∀ᶠ z in 𝓝 x,σ*(ψ z-ψ y)<0 →
      variation (K a o) B z=0 ∧ act (K a o) ψ z=0) :
    ∀ x∈closure Ω,ψ x=ψ y → {z : V | variation (K a o) B z=0 ∧ act (K a o) ψ z=0}∈𝓝 x := by
  apply whole_level_from_small_coefficients dom he qs iy ry a o sign _ known
  apply marks_of_chart_certificates sub
  exact fun _ ep => physical_finite_jet_mark qs.flux chart sub rp op image onto sv speed j anchor flat
    arcPos arc turn survives nz ep

#print axioms whole_level_from_finite_jet_chart
#print axioms sizeFactor_continuousAt
#print axioms whole_level_from_small_coefficients
#print axioms marks_of_chart_certificates
end QSR.FrontCramer
