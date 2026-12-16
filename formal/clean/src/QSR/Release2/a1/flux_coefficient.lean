import QSR.TokamakNondegenerateTheorem
import QSR.RegularProfile

noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.FluxTransport QSR.Rotation QSR.RotationVariation
open QSR.MagneticOrbit QSR.CommutingFlows QSR.VacuumRank Set Filter Matrix
open scoped Topology ContDiff

/-- Ratio of the rotation's poloidal-flux differential to the original
differential. Its value on the critical axis will be supplied by the local tube. -/
def rotationFluxCoefficient (B : Field) (ψ : Scalar) (a o x : V) : ℝ :=
  ((B x ×₃ K a o x) ⬝ᵥ grad ψ x) / (grad ψ x ⬝ᵥ grad ψ x)

private theorem parallel_of_cross_zero {n v : V} (nz : n ≠ 0) (h : n ×₃ v = 0) :
    ∃ r : ℝ, r • n = v := by
  have nl : ¬ LinearIndependent ℝ ![n,v] :=
    fun hi => (crossProduct_ne_zero_iff_linearIndependent.mpr hi) h
  rw [LinearIndependent.pair_iff' nz] at nl
  push_neg at nl
  exact nl

theorem rotationFluxCoefficient_factor {B : Field} {ψ : Scalar} {a o x : V}
    (regular : grad ψ x ≠ 0) (bt : B x ⬝ᵥ grad ψ x = 0) (kt : act (K a o) ψ x = 0) :
    B x ×₃ K a o x = rotationFluxCoefficient B ψ a o x • grad ψ x := by
  have iden (n b k : V) : n ×₃ (b ×₃ k) = (k ⬝ᵥ n) • b - (b ⬝ᵥ n) • k := by
    funext i; fin_cases i <;> simp [cross_apply,dotProduct, Fin.sum_univ_three] <;> ring
  have zk : K a o x ⬝ᵥ grad ψ x = 0 := by simpa [act,eval_grad] using kt
  obtain ⟨r,hr⟩ := parallel_of_cross_zero (v:=B x ×₃ K a o x) regular (by rw [iden,bt,zk]; simp)
  have nz := dotProduct_self_eq_zero.not.mpr regular
  unfold rotationFluxCoefficient
  rw [← hr,smul_dotProduct,smul_eq_mul,mul_div_cancel_right₀ _ nz]

theorem rotationFluxCoefficient_smooth {Ω : Set V} {B : Field} {p ψ : Scalar}
    (he : Equilibrium Ω B p) (hf : Flux Ω B p ψ) {a o x : V} (hx : x ∈ closure Ω)
    (regular : grad ψ x ≠ 0) : ContDiffAt ℝ ∞ (rotationFluxCoefficient B ψ a o) x := by
  have n := coordGradient.contDiff.contDiffAt.comp x
    ((smoothAt_of_near hf.smoothFlux hx).fderiv_right (m := ∞) (by simp))
  have k : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have cross := (crossCLM.contDiff.contDiffAt.comp x (smoothAt_of_near he.smoothB hx)).clm_apply k.contDiffAt
  exact ((dotCLM.contDiff.contDiffAt.comp x cross).clm_apply n).div
    ((dotCLM.contDiff.contDiffAt.comp x n).clm_apply n) (dotProduct_self_eq_zero.not.mpr regular)

private theorem curl_scale_gradient {A ψ : Scalar} {x : V}
    (dA : DifferentiableAt ℝ A x) (dψ : ContDiffAt ℝ 2 ψ x) :
    curl (fieldJet (fun y => A y • grad ψ y) x) = grad A x ×₃ grad ψ x := by
  have dg : DifferentiableAt ℝ (grad ψ) x := coordGradient.differentiableAt.comp x
    ((dψ.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl)
  have formula (i j : Fin 3) : fieldJet (fun y => A y • grad ψ y) x i j =
      A x * fieldJet (grad ψ) x i j + grad A x i * grad ψ x j := by
    simp [fieldJet,grad,fderiv_smul dA dg,ContinuousLinearMap.add_apply]
  have rule : curl (fieldJet (fun y => A y • grad ψ y) x) =
      grad A x ×₃ grad ψ x + A x • curl (fieldJet (grad ψ) x) := by
    funext i; fin_cases i <;> simp [curl,formula,cross_apply] <;> ring
  rw [rule,curl_grad dψ,smul_zero,add_zero]

theorem rotationFluxCoefficient_tangential_derivative {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u)
    {a o : V} (inv : ∀ y∈closure Ω, variation (K a o) B y=0 ∧ act (K a o) ψ y=0)
    {x : V} (hx : x∈Ω) (reg : grad ψ x ≠ 0) {w : V} (wt : w ⬝ᵥ grad ψ x = 0) :
    fderiv ℝ (rotationFluxCoefficient B ψ a o) x w = 0 := by
  let A := rotationFluxCoefficient B ψ a o
  have ins := subset_closure hx
  have sp := smoothAt_of_near q.flux.smoothFlux ins
  have nc := coordGradient.continuous.continuousAt.comp (sp.fderiv_right (m:=∞) (by simp)).continuousAt
  have near : (fun y => B y ×₃ K a o y) =ᶠ[𝓝 x] fun y => A y • grad ψ y := by
    filter_upwards [ho.isOpen.mem_nhds hx, nc.eventually_ne reg] with y hy nz
    exact rotationFluxCoefficient_factor nz (q.flux.fieldTangent y hy) (inv y (subset_closure hy)).2
  have ck : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have dk : fderiv ℝ (K a o) x = crossCLM a :=
    ((crossCLM a).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)).fderiv
  have tk : (fieldJet (K a o) x).trace = 0 := by
    simp [fieldJet,Matrix.trace,Matrix.diag,dk,crossCLM,cross_apply,basisVec,Fin.sum_univ_three]
  have J : fieldJet (fun y => B y ×₃ K a o y) x = fieldJet (fun y => A y • grad ψ y) x := by
    unfold fieldJet; rw [near.fderiv_eq]
  have comm : bracket (B x) (K a o x) (fieldJet B x) (fieldJet (K a o) x) = 0 := by
    simpa [bracket,eval_fieldJet,variation] using (inv x ins).1
  have zero : grad A x ×₃ grad ψ x = 0 := by
    rw [←curl_scale_gradient (rotationFluxCoefficient_smooth he q.flux ins reg |>.differentiableAt (by simp))
      (sp.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))),←J,fieldJet_cross
      ((smoothAt_of_near he.smoothB ins).differentiableAt (by simp))
      (ck.differentiable (by simp) _),curl_cross_identity,comm,tk,he.divZero x hx]
    simp
  obtain ⟨r,hr⟩ := parallel_of_cross_zero reg (by rw [←cross_anticomm (grad A x) _,zero,neg_zero])
  change fderiv ℝ A x w = 0
  rw [←eval_grad,← hr,dotProduct_smul,wt,smul_zero]

/-- Two scalar transport equations imply constancy on each physical regular
torus, including levels with rational magnetic winding. -/
theorem strongQS_scalar_constant_on_regular_level {Ω : Set V} {B u : Field} {p ψ f : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {z : V} (iz : z∈Ω) (rz : grad ψ z≠0)
    (df : ∀ y∈{x∈closure Ω | ψ x=ψ z}, DifferentiableAt ℝ f y)
    (zero : ∀ y∈{x∈closure Ω | ψ x=ψ z}, fderiv ℝ f y (B y)=0 ∧ fderiv ℝ f y (u y)=0) :
    ∀ y∈closure Ω, ψ y=ψ z → f y=f z := by
  let S := {x∈closure Ω | ψ x=ψ z}
  have hz : z∈S := ⟨subset_closure iz,rfl⟩
  obtain ⟨compact,inside,regular⟩ := tokamak_regular_level_geometry ho hq.flux iz rz
  obtain ⟨flows⟩ := strongQS_regular_surface_commuting_flows ho he hq iz rz
  let F (v : ℝ×ℝ) (a : S) := flows.magnetic v.1 (flows.generator v.2 a)
  have one (a : S) : F 0 a=a := by simp [F,flows.magnetic_zero,flows.generator_zero]
  have plus (s t : ℝ×ℝ) (a : S) : F (s+t) a=F s (F t a) := by
    simp only [F,Prod.fst_add,Prod.snd_add,flows.magnetic_add,flows.generator_add]
    rw [flows.commute t.1 s.2]
  have mag (a : S) (s t : ℝ) : HasDerivAt (fun r => (F (r,t) a : V)) (B (F (s,t) a)) s :=
    flows.magnetic_ode (flows.generator t a) s
  have gen (a : S) (s t : ℝ) : HasDerivAt (fun r => (F (s,r) a : V)) (u (F (s,t) a)) t := by
    simpa only [F,flows.commute] using flows.generator_ode (flows.magnetic s a) t
  have cb (y : V) (m : y∈S) := (smoothAt_of_near he.smoothB (subset_closure (inside m))).continuousAt
  have cu (y : V) (m : y∈S) := (smoothAt_of_near hq.smoothU (subset_closure (inside m))).continuousAt
  obtain ⟨b₀,hb⟩ := compact.exists_bound_of_continuousOn (fun y m => (cb y m).continuousWithinAt)
  obtain ⟨u₀,hu⟩ := compact.exists_bound_of_continuousOn (fun y m => (cu y m).continuousWithinAt)
  let M := max 0 (max b₀ u₀)
  have vel (a : S) := physical_orbit_velocity (f:=fun v => (F v a : V)) (a:V) (congrArg Subtype.val (one a))
    (mag a) (gen a) (cb _ a.2) (cu _ a.2) M (le_max_left ..) (fun v =>
      ⟨(hb _ (F v a).2).trans ((le_max_left ..).trans (le_max_right ..)),
       (hu _ (F v a).2).trans ((le_max_right ..).trans (le_max_right ..))⟩)
  have constant {X : Field} {γ : ℝ → S} (ode : ∀ t, HasDerivAt (fun s => (γ s : V)) (X (γ t)) t)
      (van : ∀ y : S, fderiv ℝ (f) (y:V) (X y)=0) (s : ℝ) : f (γ s)=f (γ 0) := by
    have der (t : ℝ) : HasDerivAt (fun r => f (γ r)) 0 t := by
      exact van (γ t) ▸ (df _ (γ t).2).hasFDerivAt.comp_hasDerivAt (f:=fun r : ℝ => (γ r : V)) t (ode t)
    have bound := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f':=fun _ => 0) (fun t _ => (der t).hasDerivWithinAt) (C:=0) (fun _ _ => by simp)
      (mem_univ (0:ℝ)) (mem_univ s)
    simpa [←dist_eq_norm] using bound
  intro y hy yl
  let mark : S := ⟨z,hz⟩
  obtain ⟨⟨s,t⟩,hit⟩ := strongQS_orbit_transitive hq inside regular (fun _ m _ n => m.2.trans n.2.symm)
    (strongQS_regular_flux_surface_pathConnected ho he hq iz rz).isConnected.isPreconnected F one plus vel mark ⟨y,hy,yl⟩
  have d1 := constant (γ:=fun r => flows.generator r mark) (flows.generator_ode mark)
    (fun x => (zero _ x.2).2) t
  have d2 := constant (γ:=fun r => flows.magnetic r (flows.generator t mark)) (flows.magnetic_ode _)
    (fun x => (zero _ x.2).1) s
  have e := congrArg Subtype.val hit
  change (flows.magnetic s (flows.generator t mark) : V)=y at e
  simpa only [flows.magnetic_zero,flows.generator_zero,e,mark] using
    (show f (flows.magnetic s (flows.generator t mark))=f (flows.generator 0 mark) from
      d2.trans (by simpa only [flows.magnetic_zero] using d1))


theorem rotationFluxCoefficient_level {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (q : StrongQS Ω B p ψ u)
    {a o : V} (inv : ∀ y∈closure Ω, variation (K a o) B y=0 ∧ act (K a o) ψ y=0)
    {z : V} (iz : z∈Ω) (rz : grad ψ z≠0) :
    ∀ y∈closure Ω, ψ y=ψ z → rotationFluxCoefficient B ψ a o y=rotationFluxCoefficient B ψ a o z := by
  obtain ⟨_,inside,regular⟩ := tokamak_regular_level_geometry ho q.flux iz rz
  apply strongQS_scalar_constant_on_regular_level ho he q iz rz
  · intro y hy
    exact (rotationFluxCoefficient_smooth he q.flux hy.1 (regular y hy)).differentiableAt (by simp)
  · intro y hy
    have h := @rotationFluxCoefficient_tangential_derivative _ _ _ _ _ ho he q _ _ inv y (inside hy) (regular y hy)
    exact ⟨h (q.flux.fieldTangent y (inside hy)),h (by rw [←q.crossEq y (inside hy),dot_cross_self])⟩

#print axioms rotationFluxCoefficient_smooth
#print axioms rotationFluxCoefficient_factor
#print axioms rotationFluxCoefficient_tangential_derivative
#print axioms strongQS_scalar_constant_on_regular_level
#print axioms rotationFluxCoefficient_level
end QSR.Target
