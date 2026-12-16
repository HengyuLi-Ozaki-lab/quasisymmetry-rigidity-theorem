import DiskLag

/-! Physical time translation of a two-disk at a variable time f(z).
The phase law is proved directly from the original generator flow. -/
noncomputable section
namespace QSR.Integration.Plate
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open Set Filter Matrix
open scoped ContDiff Topology

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {F G : Z → V}
  {c q : ℝ} {D : Set Plane} {f : Plane → ℝ}

theorem conserved (patch : GeneratorFlowPatch Ω u univ D G)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (c q s : ℝ) {z : Plane} (hz : z ∈ D) :
    let F := G ∘ clock c q
    Ψ (F (s,z)) = Ψ (F (0,z)) ∧ M F (s,z) = M F (0,z) ∧
    ∀ d, beta B q F d (s,z) = beta B q F d (0,z) := by
  have zero : clock c q (0,z) = (0,z) := by simp [clock_apply]
  have ht := mem_univ ((c*q)⁻¹*s)
  have sm := patch.regular (clock c q (s,z)) ⟨ht,hz⟩
  have sm0 := patch.regular (clock c q (0,z)) (by rw [zero]; exact ⟨patch.zeroMem,hz⟩)
  have sx : clock c q Physical.X = Physical.X := by simp [clock_apply,Physical.X]
  have sy : clock c q Physical.Y = Physical.Y := by simp [clock_apply,Physical.Y]
  have st : clock c q S = (c*q)⁻¹ • S := by simp [clock_apply,S]
  obtain ⟨mv,betaEq⟩ := strongQS_generator_flow_volume_covector ho he hq patch hz ht
  refine ⟨?_,?_,?_⟩
  · simp only [Function.comp_apply,zero]
    exact Moving.flux_raw hq patch hz ht
  · unfold M
    simp only [clock_col sm,clock_col sm0,sx,sy,st,zero]
    unfold Physical.col
    rw [map_smul,map_smul,smul_dotProduct,smul_dotProduct]
    exact congrArg (fun x : ℝ => (c*q)⁻¹ • x) mv
  · intro d
    unfold beta
    simp only [clock_col sm,clock_col sm0,Function.comp_apply,zero]
    exact congrArg (fun x : ℝ => x/q) (betaEq (clock c q d))

def shifted (F : Z → V) (f : Plane → ℝ) (z : Plane) := F (f z,z)
def form (B : Target.Field) (q : ℝ) (R : Plane → V) (d : Plane) (z : Plane) :=
  (B (R z) ⬝ᵥ colAt R d z)/q

theorem shift_column {z : Plane} (hf : DifferentiableAt ℝ f z)
    (hfz : At Ω u c q F (f z,z)) (d : Plane) :
    colAt (shifted F f) d z = Physical.col F (0,d) (f z,z) +
      partialD d f z • Physical.col F S (f z,z) := by
  have der := (hfz.smooth.differentiableAt (by norm_num)).hasFDerivAt.comp (f:=fun x => (f x,x)) z
    (hf.hasFDerivAt.prodMk (hasFDerivAt_id z))
  have id := DFunLike.congr_fun der.fderiv d
  change colAt (shifted F f) d z = fderiv ℝ F (f z,z) (partialD d f z,d) at id
  have eq : (partialD d f z,d) = (0,d) + partialD d f z • S := by
    ext <;> simp [S]
  rw [id,eq,map_add,map_smul]
  rfl

theorem area_shear (v a b : V) (x y : ℝ) :
    v ⬝ᵥ ((a + x • v) ×₃ (b + y • v)) = v ⬝ᵥ (a ×₃ b) := by
  simp [dotProduct,cross_apply,Fin.sum_univ_three]
  ring

theorem shift_laws (patch : GeneratorFlowPatch Ω u univ D G) (origin : 0 ∈ D)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p Ψ u)
    (cn : c ≠ 0) (qp : 0 < q) (sf : smooth f) :
    let F := G ∘ clock c q
    let R := shifted F f
    ∀ᶠ z : Plane in 𝓝 0,
      Ψ (R z) = Ψ (F (0,z)) ∧ mass u c q R z = M F (0,z) ∧
      ∀ d, form B q R d z = beta B q F (0,d) (0,z) + beta B q F S (0,z) * partialD d f z := by
  let A := G ∘ clock c q
  filter_upwards [patch.labelsOpen.mem_nhds origin,sf] with z hz sz
  have atz : At Ω u c q A (f z,z) :=
    clock_at patch cn qp (z:=(f z,z)) ⟨mem_univ _,hz⟩
  have eq := shift_column (sz.differentiableAt (by simp)) atz
  obtain ⟨fl,mg,be⟩ := conserved patch ho he hq c q (f z) hz
  refine ⟨fl,?_,?_⟩
  · change mass u c q (shifted A f) z = M A (0,z)
    refine Eq.trans ?_ mg
    unfold mass area
    rw [eq,eq]
    change (c*q)⁻¹ • u (A (f z,z)) ⬝ᵥ _ = M A (f z,z)
    rw [←atz.velocity,area_shear]
    rfl
  · intro d
    change form B q (shifted A f) d z = _
    unfold form
    rw [eq,←be,←be]
    change (B (A (f z,z)) ⬝ᵥ
      (Physical.col A (0,d) (f z,z) + partialD d f z • Physical.col A S (f z,z))) / q =
      beta B q A (0,d) (f z,z) + beta B q A S (f z,z)*partialD d f z
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    unfold beta
    ring

end QSR.Integration.Plate
