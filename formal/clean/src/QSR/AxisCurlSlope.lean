import QSR.AxisGram
import QSR.AxisEnergyHessian
import QSR.EndpointProfile

/-! The first transverse curl-profile constant in Cartesian magnetic jets. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Current QSR.FluxTransport QSR.VacuumRank QSR.GermFlux Matrix Set Filter
open scoped Topology ContDiff

/-- The normalized linear transverse curl coefficient of a magnetic axis.
Its arguments involve only the physical magnetic field through second order. -/
def magneticAxisCurlSlope (B : Field) (x : V) : ℝ :=
  let h := strength B x
  let lam := (B x ⬝ᵥ current B x) / h
  let Z := B x ×₃ grad (strength B) x
  lam - 2*((B x ×₃ Z) ⬝ᵥ (fderiv ℝ (current B) x Z - lam • fderiv ℝ B x Z)) /
    (h * delta B x)

private theorem flux_binormal {Ω : Set V} {B u : Field} {p ψ : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (hx : x ∈ Ω) (hz : grad ψ x = 0) :
    let Z := B x ×₃ grad (strength B) x
    Z ⬝ᵥ fderiv ℝ (grad ψ) x Z = -(B x ⬝ᵥ u x)*delta B x := by
  intro Z
  have dz : fderiv ℝ (alongB B) x Z = delta B x :=
    (eval_grad _ _ _).symm.trans ((dotProduct_comm ..).trans (triple_product_permutation _ _ _))
  have zero : Z ⬝ᵥ grad (strength B) x = 0 := (dotProduct_comm ..).trans (dot_cross_self _ _)
  have row := congrArg (fun v : V => Z ⬝ᵥ v) (axis_flux_hessian ho he hq hx hz Z)
  simp only [dotProduct_smul, dotProduct_sub, smul_eq_mul, zero, mul_zero, zero_sub,
    eval_grad, dz] at row
  apply mul_left_cancel₀ (strongQS_axis_rank ho he hq (subset_closure hx) hz)
  linear_combination row

private theorem pressure_binormal {Ω : Set V} {B : Field} {p : Scalar} {x : V} {lam : ℝ}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hx : x ∈ Ω) (par : current B x = lam • B x)
    (Z : V) :
    Z ⬝ᵥ fderiv ℝ (grad p) x Z =
      (B x ×₃ Z) ⬝ᵥ (fderiv ℝ (current B) x Z - lam • fderiv ℝ B x Z) := by
  have hb := smoothAt_of_near he.smoothB (subset_closure hx)
  have near : (fun y => current B y ×₃ B y) =ᶠ[𝓝 x] grad p := by
    filter_upwards [ho.isOpen.mem_nhds hx] with y hy using he.force y hy
  rw [← near.fderiv_eq]
  change Z ⬝ᵥ fderiv ℝ (fun y => crossCLM (current B y) (B y)) x Z = _
  rw [crossCLM.fderiv_of_bilinear ((current_smoothAt hb).differentiableAt (by simp))
    (hb.differentiableAt (by simp))]
  change Z ⬝ᵥ (current B x ×₃ fderiv ℝ B x Z + fderiv ℝ (current B) x Z ×₃ B x) = _
  rw [par]
  generalize B x = b
  generalize fderiv ℝ (current B) x Z = dj
  generalize fderiv ℝ B x Z = db
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- A single Cartesian magnetic two-jet measures the same curl coefficient K
on the whole genuine critical set. The last equality identifies its pressure
slope for every original representative on its physical side. -/
theorem strongQS_axis_curl_slope {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ K lam r e : ℝ, r ≠ 0 ∧ e ≠ 0 ∧ ∀ x ∈ closure Ω, grad ψ x = 0 →
      let Z := B x ×₃ grad (strength B) x
      u x = r • B x ∧ current B x = lam • B x ∧ magneticAxisCurlSlope B x = K ∧
      Z ⬝ᵥ fderiv ℝ (grad ψ) x Z = e ∧
      ∀ P : ℝ → ℝ, (∀ y ∈ closure Ω, p y = P (ψ y)) →
        HasDerivWithinAt (fun t => P (ψ x + e*t)) (e*(K-lam)/(2*r)) (Ici 0) 0 := by
  obtain ⟨r,lam,rn,geo⟩ := axis_uniform_energy_hessian ho he hq
  obtain ⟨h,D,hp,dn,gram⟩ := QSR.AxisGram.axis_gram_invariants ho he hq
  obtain ⟨γ,_,inside,crit,_⟩ := hq.flux.axis
  let m := γ 0
  have mi : m ∈ Ω := inside (mem_range_self 0)
  have mc := subset_closure mi
  have mz := (crit m mc).mpr (mem_range_self 0)
  let Z := fun y => B y ×₃ grad (strength B) y
  let d := fun y => Z y ⬝ᵥ fderiv ℝ (grad p) y (Z y)
  let e := -(r*h)*D
  have en : e ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero rn hp.ne')) dn
  have flux (y : V) (hy : y ∈ closure Ω) (zy : grad ψ y = 0) :
      Z y ⬝ᵥ fderiv ℝ (grad ψ) y (Z y) = e := by
    have hB : B y ⬝ᵥ B y = h := (gram y hy zy).1
    have f := flux_binormal ho he hq (inside ((crit y hy).mp zy)) zy
    simpa only [(geo y hy zy).1, dotProduct_smul, smul_eq_mul, hB, (gram y hy zy).2.1]
      using f
  let K := lam - 2*d m/(h*D)
  refine ⟨K,lam,r,e,rn,en,?_⟩
  intro x hx hz
  have xi := inside ((crit x hx).mp hz)
  obtain ⟨up,jp,_⟩ := geo x hx hz
  obtain ⟨hs,ds,_⟩ := gram x hx hz
  have same : d x = d m := by
    have ratio := QSR.EndpointProfile.axis_pressure_second_variations (v := Z m) (w := Z x)
      ho he hq.flux mc hx mz hz (by rw [flux m mc mz,flux x hx hz,div_self en]; norm_num)
    rw [flux m mc mz, flux x hx hz] at ratio
    exact (div_left_inj' en).mp ratio
  have bz : B x ⬝ᵥ B x = h := hs
  have parallel : (B x ⬝ᵥ current B x)/strength B x = lam := by
    rw [jp,dotProduct_smul,smul_eq_mul,bz,hs,mul_div_cancel_right₀ _ hp.ne']
  refine ⟨up,jp,?_,flux x hx hz,?_⟩
  · unfold magneticAxisCurlSlope
    dsimp only
    rw [parallel,← pressure_binormal ho he xi jp (Z x),hs,ds]
    change lam - 2*d x/(h*D) = K
    rw [same]
  · intro P pm
    have slope := (QSR.EndpointProfile.axis_pressure_profile_endpoint (v := Z x) (e := e)
      ho he hq.flux hx hz pm (by rw [flux x hx hz,div_self en]; norm_num)).1
    rw [flux x hx hz,div_self en,div_one] at slope
    convert slope using 1
    change e*(K-lam)/(2*r) = d x
    rw [same]
    dsimp [e,K]
    field_simp [hp.ne',dn,rn]
    ring

#print axioms strongQS_axis_curl_slope

/-- After measuring K, the complete quadratic form of the transverse current
derivative is prescribed by the two original magnetic strength coordinates.
This includes the degenerate directions tangent to the critical axis. -/
theorem strongQS_axis_current_quadratic {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ η : ℝ, η < 0 ∧ ∀ x ∈ closure Ω, grad ψ x = 0 →
      let h := strength B x
      let D := delta B x
      let lam := (B x ⬝ᵥ current B x) / h
      ∀ v : V, 2*D*((B x ×₃ v) ⬝ᵥ (fderiv ℝ (current B) x v - lam • fderiv ℝ B x v))
        = h*(magneticAxisCurlSlope B x-lam)*
          (η*(fderiv ℝ (strength B) x v)^2-(fderiv ℝ (alongB B) x v)^2) := by
  obtain ⟨η,neg,restore⟩ := axis_uniform_frequency ho he hq
  refine ⟨η,neg,?_⟩
  intro x hx hz h D lam
  obtain ⟨_,_,inside,crit,_⟩ := hq.flux.axis
  have xi := inside ((crit x hx).mp hz)
  have dn : D ≠ 0 := strongQS_axis_rank ho he hq hx hz
  have hn : h ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero x hx)
  let C := B x ⬝ᵥ u x
  have cn : C ≠ 0 := (axis_observations ho he hq xi hz).2.2
  have par : current B x = lam • B x := (axis_physical_hessian_identity ho he hq hx hz).2.1
  let Z := B x ×₃ grad (strength B) x
  let dh := fderiv ℝ (strength B) x
  let dg := fderiv ℝ (alongB B) x
  let Q := fun v : V => v ⬝ᵥ fderiv ℝ (grad p) x v
  let F := fun v : V => v ⬝ᵥ fderiv ℝ (grad ψ) x v
  let W := fun v : V => (dg v)^2 - η*(dh v)^2
  have dz : dg Z = D := (eval_grad _ _ _).symm.trans
    ((dotProduct_comm ..).trans (triple_product_permutation _ _ _))
  have ez : dh Z = 0 := (eval_grad _ _ _).symm.trans
    ((dotProduct_comm ..).trans (dot_cross_self _ _))
  have FZ : F Z = -C*D := flux_binormal ho he hq xi hz
  have form (v : V) : D * F v = -(C * W v) := by
    have row := congrArg (fun z : V => v ⬝ᵥ z) (axis_flux_hessian ho he hq xi hz v)
    simp only [dotProduct_smul,dotProduct_sub,smul_eq_mul,eval_grad,restore x hx hz,
      ContinuousLinearMap.smul_apply] at row
    change D * F v = C * (η * dh v * dh v - dg v * dg v) at row
    dsimp [W]
    linear_combination row
  have positive (v : V) (pos : 0 < W v) : D^2 * Q v = Q Z * W v := by
    have f : F v = -(C*W v)/D := (eq_div_iff dn).mpr ((mul_comm ..).trans (form v))
    have ratio : F v/F Z = W v/D^2 := by rw [f,FZ]; field_simp [cn,dn]; ring
    have r := QSR.EndpointProfile.axis_pressure_second_variations (v := Z) (w := v)
      ho he hq.flux hx hx hz hz (by change 0 < F v/F Z; rw [ratio]; exact div_pos pos (sq_pos_of_ne_zero dn))
    change Q v / F v = Q Z / F Z at r
    rw [f,FZ] at r
    field_simp [cn,dn,pos.ne'] at r
    apply mul_left_cancel₀ cn
    linear_combination r
  intro v
  have full : D^2 * Q v = Q Z * W v := by
    by_cases both : dh v = 0 ∧ dg v = 0
    · obtain ⟨hv,gv⟩ := both
      have plus : W (v+Z) = D^2 := by simp [W,hv,gv,ez,dz]
      have minus : W (v-Z) = D^2 := by simp [W,hv,gv,ez,dz]
      have p := positive (v+Z) (plus ▸ sq_pos_of_ne_zero dn)
      have m := positive (v-Z) (minus ▸ sq_pos_of_ne_zero dn)
      rw [plus] at p
      rw [minus] at m
      simp only [Q,map_add,map_sub,add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub] at p m
      simp only [Q,W,hv,gv,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sub_zero]
      linear_combination (p+m)/2
    · apply positive
      dsimp [W]
      rcases not_and_or.mp both with nn | nn
      · nlinarith [mul_pos (neg_pos.mpr neg) (sq_pos_of_ne_zero nn),sq_nonneg (dg v)]
      · nlinarith [mul_nonneg (neg_nonneg.mpr neg.le) (sq_nonneg (dh v)),sq_pos_of_ne_zero nn]
  have readK : magneticAxisCurlSlope B x = lam-2*Q Z/(h*D) := by
    unfold magneticAxisCurlSlope
    dsimp only
    rw [← pressure_binormal ho he xi par Z]
  rw [readK,← pressure_binormal ho he xi par v]
  change 2*D*Q v = h*(lam-2*Q Z/(h*D)-lam)*(η*(dh v)^2-(dg v)^2)
  field_simp [hn,dn]
  dsimp [W] at full
  linear_combination 2*h*full

#print axioms strongQS_axis_current_quadratic
end QSR.Target
