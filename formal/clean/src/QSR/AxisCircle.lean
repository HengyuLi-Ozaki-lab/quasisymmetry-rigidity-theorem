import QSR.AxisKilling

/-! Geometric tests of a Killing output on the critical set of the input flux. -/
noncomputable section
namespace QSR.Target

open QSR.LocalJet QSR.Rotation Matrix Set Filter
open scoped ContDiff Topology

/-- Any output forces the entire original critical curve into one plane and one
sphere. The equations refer to the input flux, also on the physical boundary. -/
theorem killing_output_axis_plane_sphere {Ω : Set V} {B u U : Field} {p ψ χ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (input : StrongQS Ω B p ψ u)
    (output : StrongQS Ω B p χ U) (hK : Killing Ω U) :
    ∃ a o : V, ∃ d r : ℝ, a ≠ 0 ∧ ∀ x ∈ closure Ω, grad ψ x = 0 →
      a ⬝ᵥ x = d ∧ (x - o) ⬝ᵥ (x - o) = r ∧ B x = K a o x := by
  obtain ⟨a,o,an,rot⟩ := killing_output_axis_velocity hΩ hE input output hK
  obtain ⟨γ,hγ,hin,critical,hdef⟩ := input.flux.axis
  have mem (t : ℝ) := subset_closure (hin (mem_range_self t))
  have zero (t : ℝ) := (critical _ (mem t)).mpr (mem_range_self t)
  have tangent (t : ℝ) : a ⬝ᵥ deriv γ t = 0 ∧ (γ t-o) ⬝ᵥ deriv γ t = 0 := by
    obtain ⟨k,hk⟩ := flux_axis_tangency hΩ hE input.flux hγ hin zero hdef t
    have kn : k ≠ 0 := by
      rintro rfl
      exact hE.nonzero _ (mem t) (by simpa using hk)
    have v := rot _ (mem t) (zero t)
    have ha : a ⬝ᵥ B (γ t) = 0 := by rw [v]; exact dot_self_cross _ _
    have ho : (γ t-o) ⬝ᵥ B (γ t) = 0 := by rw [v]; exact dot_cross_self _ _
    simp only [hk, dotProduct_smul, smul_eq_mul] at ha ho
    exact ⟨(mul_eq_zero.mp ha).resolve_left kn, (mul_eq_zero.mp ho).resolve_left kn⟩
  have height (t : ℝ) : HasDerivAt (fun s => a ⬝ᵥ γ s) 0 t := by
    have h := (dotCLM a).hasFDerivAt.comp_hasDerivAt t
      (hγ.1.differentiable (by simp) t).hasDerivAt
    rw [← (tangent t).1]
    exact h
  have radius (t : ℝ) : HasDerivAt (fun s => (γ s-o) ⬝ᵥ (γ s-o)) 0 t := by
    have h := ((hγ.1.differentiable (by simp) t).hasDerivAt.sub_const o).hasFDerivAt
    have F := (dotCLM.hasFDerivAt_of_bilinear h h).hasDerivAt
    convert F using 1
    change 0 = (γ t-o) ⬝ᵥ ((1:ℝ) • deriv γ t) + ((1:ℝ) • deriv γ t) ⬝ᵥ (γ t-o)
    rw [one_smul, dotProduct_comm (deriv γ t), (tangent t).2, add_zero]
  refine ⟨a,o,a ⬝ᵥ γ 0,(γ 0-o) ⬝ᵥ (γ 0-o),an,?_⟩
  intro x hx hz
  obtain ⟨t,rfl⟩ := (critical _ hx).mp hz
  exact ⟨is_const_of_deriv_eq_zero (fun s => (height s).differentiableAt)
    (fun s => (height s).deriv) t 0, is_const_of_deriv_eq_zero
    (fun s => (radius s).differentiableAt) (fun s => (radius s).deriv) t 0,
    rot _ hx hz⟩

/-- A single input with four affinely independent critical points would exclude
every alternative flux and generator in the original existential conclusion. -/
theorem four_axis_points_refute_ConjectureA {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (input : StrongQS Ω B p ψ u)
    {x : V} {y : Fin 3 → V} (hx : x ∈ closure Ω) (zx : grad ψ x = 0)
    (hy : ∀ i, y i ∈ closure Ω) (zy : ∀ i, grad ψ (y i) = 0)
    (independent : Matrix.det (fun i j => (y i - x) j) ≠ 0) :
    ¬ConjectureA := by
  intro A
  obtain ⟨χ,U,output,hK⟩ := A Ω B p hΩ hE ⟨ψ,u,input⟩
  obtain ⟨a,o,d,r,an,axis⟩ := killing_output_axis_plane_sphere hΩ hE input output hK
  apply an
  apply Matrix.eq_zero_of_mulVec_eq_zero independent
  funext i
  change (y i - x) ⬝ᵥ a = 0
  rw [dotProduct_comm, dotProduct_sub, (axis _ (hy i) (zy i)).1, (axis _ hx zx).1, sub_self]

theorem compact_axis_range {γ : ℝ → V} (hγ : AxisParam γ) : IsCompact (range γ) := by
  have per : Function.Periodic γ (2 * Real.pi) := fun s =>
    (hγ.2.2 _ _).mpr ⟨1, by simp⟩
  rw [← per.image_Icc Real.two_pi_pos 0]
  exact isCompact_Icc.image hγ.1.continuous

/-- A regular closed parametrization following a fixed nonzero rotation covers
the whole section of its sphere, including points initially outside the domain. -/
theorem axis_fills_circle {γ : ℝ → V} {a o : V} {r : ℝ}
    (hγ : AxisParam γ) (an : a ≠ 0) (hr : 0 < r)
    (plane : ∀ t, a ⬝ᵥ (γ t-o) = 0)
    (sphere : ∀ t, (γ t-o) ⬝ᵥ (γ t-o) = r)
    (vel : ∀ t, ∃ k : ℝ, a ×₃ (γ t-o) = k • deriv γ t)
    {y : V} (yp : a ⬝ᵥ (y-o) = 0) (yr : (y-o) ⬝ᵥ (y-o) = r) : y ∈ range γ := by
  let v := y-o
  have aa : a ⬝ᵥ a ≠ 0 := dotProduct_self_eq_zero.not.mpr an
  obtain ⟨s,hs⟩ := axis_height_rolle hγ (a ×₃ v)
  obtain ⟨k,hk⟩ := vel s
  have perp : v ⬝ᵥ (γ s-o) = 0 := by
    have e := cross_dot_cross a v a (γ s-o)
    rw [hk, dotProduct_smul, hs, smul_zero, plane, zero_mul, sub_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left aa
  let F : V → ℝ := fun x => v ⬝ᵥ (x-o)
  have fc : Continuous F := (dotCLM v).continuous.comp (continuous_id.sub continuous_const)
  obtain ⟨x,⟨t,rfl⟩,maximal⟩ := (compact_axis_range hγ).exists_isMaxOn
    (range_nonempty γ) fc.continuousOn
  have pos : 0 ≤ v ⬝ᵥ (γ t-o) := perp ▸ (show F (γ s) ≤ F (γ t) from maximal (mem_range_self s))
  have loc : IsLocalMax (F ∘ γ) t := Filter.Eventually.of_forall
    fun z => maximal (mem_range_self z)
  have dh : HasDerivAt (F ∘ γ) (v ⬝ᵥ deriv γ t) t :=
    (dotCLM v).hasFDerivAt.comp_hasDerivAt t
      ((hγ.1.differentiable (by simp) t).hasDerivAt.sub_const o)
  have ort : v ⬝ᵥ deriv γ t = 0 := dh.deriv.symm.trans loc.deriv_eq_zero
  obtain ⟨j,hj⟩ := vel t
  have triple : v ⬝ᵥ (a ×₃ (γ t-o)) = 0 := by rw [hj, dotProduct_smul, ort, smul_zero]
  let w := γ t-o
  have vp : v ⬝ᵥ a = 0 := (dotProduct_comm _ _).trans yp
  have vr : v ⬝ᵥ v = r := yr
  have wp : a ⬝ᵥ w = 0 := plane t
  have wr : w ⬝ᵥ w = r := sphere t
  have gram (l b c : V) :
      (l ⬝ᵥ (b ×₃ c))^2 =
      (l ⬝ᵥ l)*((b ⬝ᵥ b)*(c ⬝ᵥ c)-(b ⬝ᵥ c)^2)
      - (l ⬝ᵥ b)*((l ⬝ᵥ b)*(c ⬝ᵥ c)-(l ⬝ᵥ c)*(b ⬝ᵥ c))
      + (l ⬝ᵥ c)*((l ⬝ᵥ b)*(b ⬝ᵥ c)-(l ⬝ᵥ c)*(b ⬝ᵥ b)) := by
    simp [dotProduct, cross_apply, Fin.sum_univ_three]
    ring
  change v ⬝ᵥ (a ×₃ w) = 0 at triple
  have e := gram v a w
  rw [triple, vp, vr, wr, wp] at e
  have eq : (a ⬝ᵥ a) * ((v ⬝ᵥ w)^2 - r^2) = 0 := by linarith only [e]
  have sq := (mul_eq_zero.mp eq).resolve_left aa
  have same : v ⬝ᵥ w = r := by
    change 0 ≤ v ⬝ᵥ w at pos
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp sq)) with h | h
    · exact h
    · linarith
  have diff : v-w = 0 := dotProduct_self_eq_zero.mp (by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm w v, vr, wr, same, sub_self])
  exact ⟨t, sub_left_inj.mp (sub_eq_zero.mp diff).symm⟩

/-- The critical set in the physical closure is exactly a full Euclidean
circle in ambient space with positive squared radius. -/
theorem killing_output_axis_is_circle {Ω : Set V} {B u U : Field} {p ψ χ : Scalar}
    (hΩ : Domain Ω) (hE : Equilibrium Ω B p) (input : StrongQS Ω B p ψ u)
    (output : StrongQS Ω B p χ U) (hK : Killing Ω U) :
    ∃ a c : V, ∃ r : ℝ, a ≠ 0 ∧ 0 < r ∧
      ∀ y : V, (y ∈ closure Ω ∧ grad ψ y = 0) ↔
        a ⬝ᵥ (y-c) = 0 ∧ (y-c) ⬝ᵥ (y-c) = r := by
  obtain ⟨a,o,d,r,an,data⟩ := killing_output_axis_plane_sphere hΩ hE input output hK
  obtain ⟨γ,hγ,hin,critical,hdef⟩ := input.flux.axis
  have mem (t : ℝ) := subset_closure (hin (mem_range_self t))
  have zero (t : ℝ) := (critical _ (mem t)).mpr (mem_range_self t)
  have old (t : ℝ) := data _ (mem t) (zero t)
  let z := (d - a ⬝ᵥ o)/(a ⬝ᵥ a)
  let c := o + z • a
  let q := r-z*(d-a ⬝ᵥ o)
  have az : z*(a ⬝ᵥ a) = d - a ⬝ᵥ o := div_mul_cancel₀ _ (dotProduct_self_eq_zero.not.mpr an)
  have shift (x : V) : x-c = (x-o)-z • a := by dsimp [c]; abel
  have plane (t : ℝ) : a ⬝ᵥ (γ t-c) = 0 := by
    rw [shift, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul, az, (old t).1, sub_self]
  have sphere (t : ℝ) : (γ t-c) ⬝ᵥ (γ t-c) = q := by
    rw [shift]
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (γ t-o) a, dotProduct_sub, (old t).1, (old t).2.1, az]
    dsimp [q]
    have previous := (old t).2.1
    simp only [sub_dotProduct, dotProduct_sub] at previous
    linarith only [previous]
  have rot (t : ℝ) : a ×₃ (γ t-c) = B (γ t) := by
    rw [shift, map_sub, map_smul, cross_self, smul_zero, sub_zero]
    exact (old t).2.2.symm
  have pos : 0 < q := by
    rw [← sphere 0]
    apply lt_of_le_of_ne (by simp [dotProduct, Finset.sum_nonneg, mul_self_nonneg])
    apply Ne.symm
    apply dotProduct_self_eq_zero.not.mpr
    intro e
    exact hE.nonzero _ (mem 0) (by rw [← rot, e, map_zero])
  refine ⟨a,c,q,an,pos,?_⟩
  intro y
  constructor
  · rintro ⟨hy,hz⟩
    obtain ⟨t,rfl⟩ := (critical _ hy).mp hz
    exact ⟨plane t, sphere t⟩
  · rintro ⟨hp,hs⟩
    have hit := axis_fills_circle hγ an pos plane sphere (fun t => by
      rw [rot]
      exact flux_axis_tangency hΩ hE input.flux hγ hin zero hdef t) hp hs
    exact ⟨subset_closure (hin hit), (critical _ (subset_closure (hin hit))).mpr hit⟩

#print axioms killing_output_axis_is_circle

#print axioms killing_output_axis_plane_sphere
#print axioms four_axis_points_refute_ConjectureA
end QSR.Target
