import QSR.Release2.a3_turn.turn_intrinsic

/-! A bilateral Cramer germ on the original physical collar. -/
noncomputable section
namespace QSR.FrontCramer.Turn
open QSR.LocalJet QSR.Target QSR.FrontCramer QSR.FluxTransport QSR.RotationVariation QSR.VacuumRank
open QSR.TokamakMeridionalObstruction Set Filter Matrix
open scoped Topology ContDiff
open private positive_strength total_smooth from QSR.Release2.a3_divergence.physical_cramer
open private grad_smooth from QSR.RankNecessity
open private generator_total from QSR.TransverseFlux
open private power_tangent offset_tangent normal_one act_smooth from QSR.Release2.a3_turn.turn_intrinsic

/-- The three actual directions determine arbitrary real covectors. -/
theorem frame_ext {Ω : Set V} {B u : Field} {p ψ : Scalar} (he : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) {x : V} (ix : x∈Ω) (reg : grad ψ x≠0) {φ χ : V→L[ℝ]ℝ}
    (n : φ (fluxNormal ψ x)=χ (fluxNormal ψ x)) (e : φ (eField B x)=χ (eField B x))
    (t : φ (u x)=χ (u x)) : φ=χ := by
  let G := grad ψ x
  let A : Matrix (Fin 3) (Fin 3) ℝ := ![G,B x,u x]
  have detA : A.det≠0 := by
    rw [show A.det=G ⬝ᵥ (B x ×₃ u x) from (triple_product_eq_det ..).symm,qs.crossEq x ix]
    exact dotProduct_self_eq_zero.not.mpr reg
  have gne : (G ⬝ᵥ G)⁻¹≠0 := inv_ne_zero (dotProduct_self_eq_zero.not.mpr reg)
  have rne := inv_ne_zero (Real.sqrt_pos.mpr (positive_strength he ix)).ne'
  simp only [fluxNormal,map_smul,smul_eq_mul] at n
  simp only [eField,map_smul,smul_eq_mul] at e
  have g : φ G=χ G := mul_left_cancel₀ gne n
  have b : φ (B x)=χ (B x) := mul_left_cancel₀ rne e
  have sur := Matrix.vecMul_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr detA))
  ext y
  obtain ⟨v,rfl⟩ := sur y
  change φ (v ᵥ* A)=χ (v ᵥ* A)
  rw [Matrix.vecMul_eq_sum,Fin.sum_univ_three]
  change φ (v 0 • G+v 1 • B x+v 2 • u x)=χ (v 0 • G+v 1 • B x+v 2 • u x)
  simp only [map_add,map_smul,g,b,t]

theorem coefficient_germ {Ω : Set V} {B u : Field} {p ψ f : Scalar} (ho : Domain Ω)
    (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {x : V} (hx : x∈Ω) (reg : grad ψ x≠0)
    (c : ℝ) (j : ℕ) (H : ℝ→ℝ) (sf : ∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ f z)
    (sh : ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ H (offset ψ c z))
    (present : totalPressure p B =ᶠ[𝓝 x] fun z => H (offset ψ c z)+(offset ψ c z)^j*f z)
    (nonzero : det B p ψ f x≠0) :
    CoefficientGerm B p ψ (act (eField B) (value B f) x/det B p ψ f x) (-value B f x/det B p ψ f x) x := by
  let E := eField B
  let N := fluxNormal ψ
  let v := value B f
  let T := totalPressure p B
  let q := labelQ B p
  let D := det B p ψ f
  let s := offset ψ c
  let l (z : V) := act E v z/D z
  let m (z : V) := -v z/D z
  have regNear := (grad_smooth (smoothAt_of_near qs.flux.smoothFlux (subset_closure hx))).continuousAt.eventually_ne reg
  have sm (z : V) (iz : z∈Ω) (rz : grad ψ z≠0) (fz : ContDiffAt ℝ ∞ f z) :
      ContDiffAt ℝ ∞ v z ∧ ContDiffAt ℝ ∞ (act E v) z ∧ ContDiffAt ℝ ∞ D z := by
    have ⟨em,nm⟩ := frame_smooth he qs iz rz
    have tm := total_smooth he iz
    have vm := act_smooth em fz
    have vm' := act_smooth em vm
    exact ⟨vm,vm',((act_smooth nm tm).mul vm').sub (vm.mul (act_smooth nm (act_smooth em tm)))⟩
  have den := (sm x hx reg sf.self_of_nhds).2.2.continuousAt.eventually_ne nonzero
  obtain ⟨qeq,_,_⟩ := quotient_identities ho he qs hx reg c j H sf sh present
  refine ⟨l,m,rfl,rfl,?_⟩
  filter_upwards [ho.isOpen.mem_nhds hx,regNear,sf,den,qeq.eventuallyEq_nhds] with z iz rz fz dz eqn
  obtain ⟨vz,evz,sd⟩ := sm z iz rz fz
  refine ⟨evz.div sd dz,vz.neg.div sd dz,?_⟩
  have es := magnetic_flux_zero qs.flux iz
  have eqe : act E q z=(s z)^j*act E v z := by
    change fderiv ℝ q z (E z)=_
    rw [eqn.fderiv_eq]
    exact power_tangent j (((smoothAt_of_near qs.flux.smoothFlux (subset_closure iz)).differentiableAt (by simp)).sub_const c)
      (vz.differentiableAt (by simp)) (offset_tangent c es)
  apply frame_ext he qs iz rz
  · change act N ψ z=l z*act N T z+m z*act N q z
    rw [normal_one rz]
    change 1=act E v z/D z*act N T z+ (-v z/D z)*act N q z
    field_simp [dz]
    change act N T z*act E v z-v z*act N q z=_
    ring
  · change act E ψ z=l z*act E T z+m z*act E q z
    rw [es,eqe]
    change 0=act E v z/D z*q z+(-v z/D z)*((s z)^j*act E v z)
    rw [show q z=(s z)^j*v z from eqn.self_of_nhds]
    ring
  · change act u ψ z=l z*act u T z+m z*act u q z
    rw [show act u ψ z=0 from (interior_identities ho he qs iz).1,show act u T z=0 from generator_total ho he qs iz,
      show act u q z=0 from (generator_preserves_labelQ ho he qs iz).2]
    ring

/-- A point on a genuine magnetic arc with fast relative change of v yields an
arbitrarily small coefficient at that physical point. No division by s is used. -/
theorem small_coefficient_germ {Ω : Set V} {B u : Field} {p ψ f : Scalar} (ho : Domain Ω)
    (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {x : V} (hx : x∈Ω) (reg : grad ψ x≠0)
    (c : ℝ) (j : ℕ) (H : ℝ→ℝ) (sf : ∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ f z)
    (sh : ∀ᶠ z in 𝓝 x,DifferentiableAt ℝ H (offset ψ c z))
    (present : totalPressure p B =ᶠ[𝓝 x] fun z => H (offset ψ c z)+(offset ψ c z)^j*f z)
    {ε : ℝ} (ep : 0<ε) (vne : value B f x≠0)
    (large : ε⁻¹ < |act (fluxNormal ψ) (totalPressure p B) x *
      (act (eField B) (value B f) x / value B f x) - act (fluxNormal ψ) (labelQ B p) x|) :
    ∃ L M : ℝ,|M|<ε ∧ CoefficientGerm B p ψ L M x := by
  let v := value B f x
  let D := det B p ψ f x
  have norm : D/v=act (fluxNormal ψ) (totalPressure p B) x *
      (act (eField B) (value B f) x / value B f x) - act (fluxNormal ψ) (labelQ B p) x := by
    dsimp [D,v,det]
    field_simp
  have big : ε⁻¹ < |D/v| := norm ▸ large
  have dn : D≠0 := by
    intro zero
    simp [zero] at big
    exact ep.asymm big
  refine ⟨_,_,?_,coefficient_germ ho he qs hx reg c j H sf sh present dn⟩
  change |-v/D|<ε
  rw [abs_div] at big
  have b := (lt_div_iff₀ (abs_pos.mpr vne)).mp big
  rw [inv_mul_lt_iff₀ ep] at b
  rw [abs_div,abs_neg,div_lt_iff₀ (abs_pos.mpr dn)]
  exact b

#print axioms frame_ext
#print axioms coefficient_germ
#print axioms small_coefficient_germ
end QSR.FrontCramer.Turn
