import Collar
import QSR.AxisCircle

/-! Recenter the *output's* rotation without asserting invariance of the input
flux. This preserves the existential quantifiers in the reverse direction. -/
noncomputable section
namespace QSR.Integration
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.Collar Matrix Set Filter
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar}

def Centered (Ω : Set V) (ψ : Scalar) (a o : V) : Prop :=
  a ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ ∀ y : V,
    (y ∈ closure Ω ∧ grad ψ y = 0) ↔ a ⬝ᵥ (y-o) = 0 ∧ (y-o) ⬝ᵥ (y-o) = r

theorem centered_generator (ho : Domain Ω) (he : Equilibrium Ω B p)
    (q : StrongQS Ω B p ψ u) (kill : Killing Ω u) :
    ∃ a c, Centered Ω ψ a c ∧ ∀ x ∈ closure Ω, u x = K a c x := by
  obtain ⟨a,o,an,rep⟩ := killing_strongQS_rotation ho he q kill
  obtain ⟨γ,hγ,hin,crit,defn⟩ := q.flux.axis
  obtain ⟨b,_,bn,_,geo⟩ := strongQS_axis_geometry ho he q
  let z := (a ⬝ᵥ (γ 0-o))/(a ⬝ᵥ a)
  let c := o + z • a
  have shift (x : V) : x-c = (x-o)-z • a := by dsimp [c]; abel
  have actn (x : V) (hx : x ∈ closure Ω) : u x = K a c x := by
    rw [rep x hx,K,K,shift,map_sub _ (x-o),map_smul,cross_self,smul_zero,sub_zero]
  have mem (t : ℝ) := subset_closure (hin (mem_range_self t))
  have zero (t : ℝ) := (crit _ (mem t)).mpr (mem_range_self t)
  have rot (t : ℝ) : a ×₃ (γ t-c) = b • B (γ t) :=
    (actn _ (mem t)).symm.trans (geo _ (mem t) (zero t)).1
  have nz (t : ℝ) : a ×₃ (γ t-c) ≠ 0 := by
    rw [rot]; exact smul_ne_zero bn (he.nonzero _ (mem t))
  have vel (t : ℝ) : ∃ k : ℝ, a ×₃ (γ t-c) = k • deriv γ t := by
    obtain ⟨k,hk⟩ := flux_axis_tangency ho he q.flux hγ hin zero defn t
    exact ⟨b*k,by rw [rot,hk,smul_smul]⟩
  have tangent (t : ℝ) : a ⬝ᵥ deriv γ t = 0 ∧ (γ t-c) ⬝ᵥ deriv γ t = 0 := by
    obtain ⟨k,hk⟩ := vel t
    have kn : k ≠ 0 := by
      intro h
      exact nz t (by rw [hk,h,zero_smul])
    have ha := dot_self_cross a (γ t-c)
    have hc := dot_cross_self a (γ t-c)
    simp only [hk,dotProduct_smul,smul_eq_mul] at ha hc
    exact ⟨(mul_eq_zero.mp ha).resolve_left kn, (mul_eq_zero.mp hc).resolve_left kn⟩
  have height (t : ℝ) : HasDerivAt (fun s => a ⬝ᵥ (γ s-c)) 0 t := by
    rw [← (tangent t).1]
    exact (dotCLM a).hasFDerivAt.comp_hasDerivAt t
      ((hγ.1.differentiable (by simp) t).hasDerivAt.sub_const c)
  have plane (t : ℝ) : a ⬝ᵥ (γ t-c) = 0 := by
    have az : z*(a ⬝ᵥ a) = a ⬝ᵥ (γ 0-o) := div_mul_cancel₀ _ (dotProduct_self_eq_zero.not.mpr an)
    refine (is_const_of_deriv_eq_zero (fun s => (height s).differentiableAt)
      (fun s => (height s).deriv) t 0).trans ?_
    rw [shift,dotProduct_sub,dotProduct_smul,smul_eq_mul,az,sub_self]
  have radius (t : ℝ) : HasDerivAt (fun s => (γ s-c) ⬝ᵥ (γ s-c)) 0 t := by
    have h := ((hγ.1.differentiable (by simp) t).hasDerivAt.sub_const c).hasFDerivAt
    have F := (dotCLM.hasFDerivAt_of_bilinear h h).hasDerivAt
    convert F using 1
    change 0 = (γ t-c) ⬝ᵥ ((1:ℝ) • deriv γ t) + ((1:ℝ) • deriv γ t) ⬝ᵥ (γ t-c)
    rw [one_smul,dotProduct_comm (deriv γ t),(tangent t).2,add_zero]
  let r := (γ 0-c) ⬝ᵥ (γ 0-c)
  have sphere (t : ℝ) : (γ t-c) ⬝ᵥ (γ t-c) = r :=
    is_const_of_deriv_eq_zero (fun s => (radius s).differentiableAt) (fun s => (radius s).deriv) t 0
  have rp : 0 < r := by
    rw [← sphere 0]
    apply lt_of_le_of_ne (by simp [dotProduct, Finset.sum_nonneg, mul_self_nonneg])
    apply Ne.symm
    apply dotProduct_self_eq_zero.not.mpr
    intro e
    exact nz 0 (by rw [e,map_zero])
  refine ⟨a,c,⟨an,r,rp,?_⟩,actn⟩
  intro y
  constructor
  · rintro ⟨hy,hz⟩
    obtain ⟨t,rfl⟩ := (crit _ hy).mp hz
    exact ⟨plane t,sphere t⟩
  · rintro ⟨hp,hs⟩
    have hit := axis_fills_circle hγ an rp plane sphere vel hp hs
    exact ⟨subset_closure (hin hit),(crit _ (subset_closure (hin hit))).mpr hit⟩

theorem estimates_of_killing (ho : Domain Ω) (he : Equilibrium Ω B p)
    (q : StrongQS Ω B p ψ u) (kill : Killing Ω u) :
    ∃ a c, Centered Ω ψ a c ∧ FrontEstimates Ω B p ψ a c := by
  obtain ⟨a,c,cent,actn⟩ := centered_generator ho he q kill
  refine ⟨a,c,cent,?_⟩
  intro α w side _ _ _
  apply germ_estimate ho he q.flux side.inside side.regular
  filter_upwards [ho.isOpen.mem_nhds side.inside] with x hx
  have e : u =ᶠ[𝓝 x] K a c := by
    filter_upwards [ho.isOpen.mem_nhds hx] with y hy
    exact actn y (subset_closure hy)
  have ident := interior_identities ho he q hx
  change variation (K a c) B x = 0 ∧ act (K a c) ψ x = 0
  rw [variation,act,← e.eq_of_nhds,← e.fderiv_eq (𝕜:=ℝ)]
  exact ⟨ident.2.1,ident.1⟩

theorem output_iff_weighted_witness (ho : Domain Ω) (he : Equilibrium Ω B p) :
    (∃ χ U, StrongQS Ω B p χ U ∧ Killing Ω U) ↔
      ∃ χ U, StrongQS Ω B p χ U ∧ ∃ a c, Centered Ω χ a c ∧ FrontEstimates Ω B p χ a c := by
  constructor
  · rintro ⟨χ,U,q,hk⟩
    exact ⟨χ,U,q,estimates_of_killing ho he q hk⟩
  · rintro ⟨χ,U,q,a,c,⟨an,r,rp,circle⟩,est⟩
    obtain ⟨F,_,_,_,sq,kill,_⟩ := (closed_iff_estimates ho he q an rp circle).mpr est
    exact ⟨F ∘ χ,K a c,sq,kill⟩

end QSR.Integration
