import AxisData
import QSR.TokamakFlowInvariants
import QSR.TokamakRegularInterface
import QSR.AxisCurlSlope

/-!
Physical identities on the label plane. The ordered columns are (s,X,Y).
Write q for the axial speed and c for the original proportionality u = c B on
the axis. The scaled fields are B/q and u/(cq). The corresponding flux,
pressure and pairing are (ψ-ψ₀)/(cq²), p/q² and u·B/(cq²).
-/
noncomputable section
namespace QSR.Physical
open QSR.Target QSR.LocalJet QSR.Current QSR.FluxTransport Matrix Set Filter
open scoped ContDiff Topology

abbrev Z := ℝ × ℝ × ℝ
def S : Z := (1,0,0)
def X : Z := (0,1,0)
def Y : Z := (0,0,1)
def col (F : Z → V) (d z : Z) := fderiv ℝ F z d
def magnetic (B : Target.Field) (q : ℝ) (F : Z → V) (z : Z) : V := q⁻¹ • B (F z)
def M (F : Z → V) (z : Z) := col F S z ⬝ᵥ (col F X z ×₃ col F Y z)
def I (B : Target.Field) (q : ℝ) (F : Z → V) (z : Z) :=
  magnetic B q F z ⬝ᵥ (col F X z ×₃ col F Y z)
def flux (ψ : Scalar) (c q ψ₀ : ℝ) (F : Z → V) (z : Z) :=
  (ψ (F z) - ψ₀) / (c*q^2)
def beta (B : Target.Field) (q : ℝ) (F : Z → V) (d z : Z) :=
  (B (F z) ⬝ᵥ col F d z) / q
def transverseCurl (B : Target.Field) (q : ℝ) (F : Z → V) (z : Z) :=
  fderiv ℝ (beta B q F Y) z X - fderiv ℝ (beta B q F X) z Y

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {q c ψ₀ : ℝ}
  {F : Z → V} {z : Z}

/-- Pointwise flow geometry. No inverse map or choice of gauge is needed here. -/
structure At (Ω : Set V) (u : Target.Field) (c q : ℝ) (F : Z → V) (z : Z) : Prop where
  speed : 0 < q
  ratio : c ≠ 0
  inside : F z ∈ Ω
  smooth : ContDiffAt ℝ 2 F z
  velocity : col F S z = (c*q)⁻¹ • u (F z)

private theorem split (b t x y : V) :
    (t ⬝ᵥ (x ×₃ y)) • b =
      (b ⬝ᵥ (x ×₃ y)) • t - (y ⬝ᵥ (b ×₃ t)) • x + (x ⬝ᵥ (b ×₃ t)) • y := by
  funext i
  fin_cases i <;> simp [dotProduct,cross_apply,Fin.sum_univ_three] <;> ring

private theorem exterior (L : Jet) (x y : V) :
    ((x ᵥ* L) ⬝ᵥ y) - ((y ᵥ* L) ⬝ᵥ x) = curl L ⬝ᵥ (x ×₃ y) := by
  simp [curl,Matrix.vecMul,dotProduct,cross_apply,Fin.sum_univ_three]
  ring

theorem At.dflux (atF : At Ω u c q F z) (hq : StrongQS Ω B p ψ u) (ψ₀ : ℝ) (d : Z) :
    fderiv ℝ (flux ψ c q ψ₀ F) z d =
      col F d z ⬝ᵥ (magnetic B q F z ×₃ col F S z) := by
  have dp := (smoothAt_of_near hq.flux.smoothFlux (subset_closure atF.inside)).differentiableAt (by simp)
  have df := atF.smooth.differentiableAt (by norm_num)
  have h := ((dp.hasFDerivAt.comp z df.hasFDerivAt).sub_const ψ₀).mul_const' (c*q^2)⁻¹
  have heq : flux ψ c q ψ₀ F = fun y => ((ψ ∘ F) y - ψ₀)*(c*q^2)⁻¹ := by
    funext y
    exact div_eq_mul_inv _ _
  rw [heq,h.fderiv,atF.velocity]
  change fderiv ℝ ψ (F z) (col F d z) * (c*q^2)⁻¹ = _
  rw [← eval_grad,← hq.crossEq _ atF.inside]
  simp only [magnetic,LinearMap.map_smul₂,map_smul,dotProduct_smul,smul_eq_mul,LinearMap.smul_apply,_root_.mul_inv_rev,← inv_pow]
  ring

theorem At.decomposition (atF : At Ω u c q F z) (hq : StrongQS Ω B p ψ u) (ψ₀ : ℝ) :
    M F z • magnetic B q F z = I B q F z • col F S z -
      fderiv ℝ (flux ψ c q ψ₀ F) z Y • col F X z +
      fderiv ℝ (flux ψ c q ψ₀ F) z X • col F Y z := by
  rw [atF.dflux hq,atF.dflux hq]
  exact split _ _ _ _

private theorem At.dbeta (atF : At Ω u c q F z) (he : Equilibrium Ω B p) (d e : Z) :
    fderiv ℝ (beta B q F e) z d =
    (B (F z) ⬝ᵥ fderiv ℝ (fderiv ℝ F) z d e +
      fderiv ℝ B (F z) (col F d z) ⬝ᵥ col F e z) / q := by
  have df := atF.smooth.differentiableAt (by norm_num)
  have db := (smoothAt_of_near he.smoothB (subset_closure atF.inside)).differentiableAt (by simp)
  have dd := (atF.smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have dh := (ContinuousLinearMap.apply ℝ V e).hasFDerivAt.comp z dd.hasFDerivAt
  have both := (dotCLM.hasFDerivAt_of_bilinear (db.hasFDerivAt.comp z df.hasFDerivAt) dh).mul_const' q⁻¹
  unfold beta
  simp only [div_eq_mul_inv]
  exact DFunLike.congr_fun both.fderiv d

/-- The mixed position derivatives cancel. This identity holds through a critical point. -/
theorem At.curl_current (atF : At Ω u c q F z) (he : Equilibrium Ω B p) :
    transverseCurl B q F z = (q⁻¹ • current B (F z)) ⬝ᵥ (col F X z ×₃ col F Y z) := by
  unfold transverseCurl
  rw [atF.dbeta he,atF.dbeta he,atF.smooth.isSymmSndFDerivAt (by norm_num) X Y,
    ← sub_div,add_sub_add_left_eq_sub,← eval_fieldJet,← eval_fieldJet,exterior,smul_dotProduct,
    smul_eq_mul,inv_mul_eq_div]
  rfl

/-- Morse labels put the normalized flux into this quadratic form. -/
def morse (a b : ℝ) (z : Z) : ℝ := (b*z.2.1^2 + a*z.2.2^2)/2

theorem dmorse (a b : ℝ) (z : Z) :
    fderiv ℝ (morse a b) z X = b*z.2.1 ∧ fderiv ℝ (morse a b) z Y = a*z.2.2 := by
  let l := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let m := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have dl := l.hasFDerivAt (x := z)
  have dm := m.hasFDerivAt (x := z)
  have d := (((dl.mul dl).const_mul b).add ((dm.mul dm).const_mul a)).mul_const' ((2:ℝ)⁻¹)
  have me : morse a b = fun w => (b*(l w*l w) + a*(m w*m w))*(2:ℝ)⁻¹ := by
    funext w
    simp [morse,l,m,div_eq_mul_inv,pow_two]
  rw [me,d.fderiv]
  constructor <;> simp [X,Y,l,m,ContinuousLinearMap.smulRight_apply] <;> ring

theorem At.magnetic_equation (atF : At Ω u c q F z) (hq : StrongQS Ω B p ψ u)
    {a b : ℝ} (labels : flux ψ c q ψ₀ F =ᶠ[𝓝 z] morse a b) :
    M F z • magnetic B q F z = I B q F z • col F S z -
      (a*z.2.2) • col F X z + (b*z.2.1) • col F Y z := by
  rw [atF.decomposition hq ψ₀,labels.fderiv_eq,(dmorse a b z).1,(dmorse a b z).2]

theorem At.curl_split (atF : At Ω u c q F z) (he : Equilibrium Ω B p)
    {p' C' : ℝ} (j : current B (F z) = (-C') • B (F z) - p' • u (F z)) :
    transverseCurl B q F z = -M F z * (c*p') - I B q F z * C' := by
  have qp := atF.speed
  have cn := atF.ratio
  rw [atF.curl_current he,j]
  unfold I M magnetic
  rw [atF.velocity]
  simp only [smul_dotProduct,sub_dotProduct,smul_eq_mul]
  field_simp
  ring

def pressure (P : ℝ → ℝ) (c q ψ₀ : ℝ) (r : ℝ) := P (ψ₀ + c*q^2*r)/q^2
def pairing (C : ℝ → ℝ) (c q ψ₀ : ℝ) (r : ℝ) := C (ψ₀ + c*q^2*r)/(c*q^2)

/-- At one physical point the normalized profile derivatives are c P' and C'. -/
theorem At.profile_rates (atF : At Ω u c q F z) (ψ₀ : ℝ) {P C : ℝ → ℝ}
    (dp : DifferentiableAt ℝ P (ψ (F z))) (dc : DifferentiableAt ℝ C (ψ (F z))) :
    HasDerivAt (pressure P c q ψ₀) (c*deriv P (ψ (F z))) (flux ψ c q ψ₀ F z) ∧
    HasDerivAt (pairing C c q ψ₀) (deriv C (ψ (F z))) (flux ψ c q ψ₀ F z) := by
  have cn := atF.ratio
  have qp := atF.speed
  let r := flux ψ c q ψ₀ F z
  let f := fun t : ℝ => ψ₀ + c*q^2*t
  have df : HasDerivAt f (c*q^2) r := by
    simpa [f] using ((hasDerivAt_id' r).const_mul (c*q^2)).const_add ψ₀
  have fr : f r = ψ (F z) := by
    unfold f r flux
    rw [mul_div_cancel₀ _ (by positivity : c*q^2 ≠ 0)]
    ring
  rw [← fr] at dp dc
  have dP := ((dp.hasDerivAt.comp r df).div_const (q^2))
  have dC := ((dc.hasDerivAt.comp r df).div_const (c*q^2))
  rw [fr,show deriv P (ψ (F z)) * (c*q^2) / q^2 = c*deriv P (ψ (F z)) by field_simp; ring] at dP
  rw [fr,mul_div_cancel_right₀ _ (by positivity : c*q^2 ≠ 0)] at dC
  exact ⟨dP,dC⟩

/-- The complete physical source holds at critical points too, given C¹ representatives
of the *original* pressure and pairing on the physical side. -/
theorem At.profile_equations (atF : At Ω u c q F z) (ho : Domain Ω)
    (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) (ψ₀ : ℝ) {P C : ℝ → ℝ}
    (pm : p =ᶠ[𝓝[Ω] F z] P ∘ ψ)
    (cm : (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] F z] C ∘ ψ)
    (ps : ContDiffAt ℝ 1 P (ψ (F z))) (cs : ContDiffAt ℝ 1 C (ψ (F z))) :
    let r := flux ψ c q ψ₀ F z
    beta B q F S z = pairing C c q ψ₀ r ∧
    transverseCurl B q F z = -M F z * deriv (pressure P c q ψ₀) r -
      I B q F z * deriv (pairing C c q ψ₀) r := by
  intro r
  have cn := atF.ratio
  have qp := atF.speed
  obtain ⟨dp,dc⟩ := atF.profile_rates (ψ := ψ) ψ₀ (ps.differentiableAt le_rfl) (cs.differentiableAt le_rfl)
  constructor
  · have cx : u (F z) ⬝ᵥ B (F z) = C (ψ (F z)) := cm.eq_of_nhdsWithin atF.inside
    have fr : ψ₀ + c*q^2*r = ψ (F z) := by
      unfold r flux
      rw [mul_div_cancel₀ _ (by positivity : c*q^2 ≠ 0)]
      ring
    unfold beta pairing
    rw [atF.velocity,dotProduct_smul,smul_eq_mul,fr,← cx,dotProduct_comm]
    field_simp
    left; ring
  · have j := profile_current_on_closure ho he hq (subset_closure atF.inside) pm cm ps cs
    unfold r
    rw [dp.deriv,dc.deriv]
    exact atF.curl_split he j

/-- At a regular point the required profile germs are supplied by the original equations. -/
theorem At.regular_source (atF : At Ω u c q F z) (ho : Domain Ω)
    (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) (ψ₀ : ℝ) (reg : grad ψ (F z) ≠ 0) :
    ∃ P C : ℝ → ℝ, (∀ᶠ y in 𝓝 (F z), TokamakRegularProfileAt Ω B u p ψ P C y) ∧
      let r := flux ψ c q ψ₀ F z
      beta B q F S z = pairing C c q ψ₀ r ∧
      transverseCurl B q F z = -M F z * deriv (pressure P c q ψ₀) r -
        I B q F z * deriv (pairing C c q ψ₀) r := by
  obtain ⟨P,pm,all⟩ := strongQS_regular_interface_profiles ho he hq
  obtain ⟨C,germ⟩ := all _ atF.inside reg
  have pr := germ.self_of_nhds
  refine ⟨P,C,germ,atF.profile_equations ho he hq ψ₀ ?_ ?_
    (pr.smoothP.of_le (by simp)) (pr.smoothC.of_le (by simp))⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy using pm y (subset_closure hy)
  · rw [nhdsWithin_eq_nhds.mpr (ho.isOpen.mem_nhds atF.inside)]
    filter_upwards [germ] with y hy
    exact hy.generator

/-- Raw generator time is rescaled by 1/(cq). -/
def clock (c q : ℝ) : Z →L[ℝ] Z :=
  ((c*q)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

theorem clock_apply (c q : ℝ) (z : Z) : clock c q z = ((c*q)⁻¹*z.1,z.2) := rfl

theorem clock_bijective (cn : c ≠ 0) (qp : 0 < q) : Function.Bijective (clock c q) := by
  have nz : c*q ≠ 0 := mul_ne_zero cn qp.ne'
  constructor
  · intro s t h
    rw [clock_apply,clock_apply,Prod.mk.injEq,mul_right_inj' (inv_ne_zero nz)] at h
    exact Prod.ext h.1 h.2
  · intro t
    exact ⟨(c*q*t.1,t.2),by rw [clock_apply]; simp only [← mul_assoc,inv_mul_cancel₀ nz,one_mul]⟩

theorem clock_col {G : Z → V} {d : Z} (sm : ContDiffAt ℝ 2 G (clock c q z)) :
    col (G ∘ clock c q) d z = col G (clock c q d) (clock c q z) := by
  have dg := sm.differentiableAt (by norm_num)
  exact DFunLike.congr_fun (dg.hasFDerivAt.comp z (clock c q).hasFDerivAt).fderiv d

theorem clock_at {G : Z → V} {J : Set ℝ} {D : Set (ℝ × ℝ)}
    (patch : GeneratorFlowPatch Ω u J D G) (cn : c ≠ 0) (qp : 0 < q)
    (mem : clock c q z ∈ J ×ˢ D) : At Ω u c q (G ∘ clock c q) z := by
  have sm := patch.regular _ mem
  refine ⟨qp,cn,patch.inside _ mem,sm.comp z (clock c q).contDiff.contDiffAt,?_⟩
  rw [clock_col sm,show clock c q S = (c*q)⁻¹ • S by simp [S,clock_apply]]
  unfold col S
  rw [map_smul]
  exact congrArg (fun x : V => (c*q)⁻¹ • x) (patch.velocity _ mem)

/-- One set of true physical constants valid at every critical point. The signed
pressure derivative uses the physical side of the flux interval. -/
structure Axis (Ω : Set V) (B u : Target.Field) (p ψ : Scalar)
    (c q K lam e : ℝ) : Prop where
  ratio : c ≠ 0
  speed : 0 < q
  side : e ≠ 0
  data : ∀ x ∈ closure Ω, grad ψ x = 0 →
    strength B x = q^2 ∧ u x = c • B x ∧ current B x = lam • B x ∧
    magneticAxisCurlSlope B x = K ∧
    ∀ P : ℝ → ℝ, (∀ y ∈ closure Ω, p y = P (ψ y)) →
      HasDerivWithinAt (fun t => P (ψ x + e*t)) (e*(K-lam)/(2*c)) (Ici 0) 0

variable {K lam e : ℝ} {x : V}

theorem physical_axis (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ c q K lam e : ℝ, Axis Ω B u p ψ c q K lam e := by
  obtain ⟨K,lam,c,e,cn,en,all⟩ := strongQS_axis_curl_slope ho he hq
  obtain ⟨_,h,_,hp,geo⟩ := strongQS_axis_geometry ho he hq
  refine ⟨c,√h,K,lam,e,cn,Real.sqrt_pos.mpr hp,en,?_⟩
  intro x hx hz
  obtain ⟨uc,j,k,_,slope⟩ := all x hx hz
  exact ⟨(geo x hx hz).2.1.trans (Real.sq_sqrt hp.le).symm,uc,j,k,slope⟩

theorem Axis.matches (ax : Axis Ω B u p ψ c q K lam e) {h a b l : ℝ}
    (laws : AxisData.AxisLaws Ω B ψ h a b l) (hx : x ∈ closure Ω) (hz : grad ψ x = 0) :
    h = q^2 ∧ l = lam := by
  obtain ⟨hs,_,j,_⟩ := ax.data _ hx hz
  obtain ⟨hs',_,jl,_⟩ := laws.laws _ hx hz
  refine ⟨hs'.symm.trans hs,?_⟩
  change (B x ⬝ᵥ current B x) / h = l at jl
  rw [j,dotProduct_smul,smul_eq_mul,show B x ⬝ᵥ B x = h from hs',
    mul_div_cancel_right₀ _ laws.positive.ne'] at jl
  exact jl.symm

theorem Axis.pressure_slope (ax : Axis Ω B u p ψ c q K lam e)
    (hx : x ∈ closure Ω) (hz : grad ψ x = 0) {P : ℝ → ℝ}
    (pm : ∀ y ∈ closure Ω, p y = P (ψ y)) (dp : DifferentiableAt ℝ P (ψ x)) :
    c*deriv P (ψ x) = (K-lam)/2 := by
  obtain ⟨_,_,_,_,slope⟩ := ax.data _ hx hz
  let f := fun t : ℝ => ψ x + e*t
  have df : HasDerivAt f e 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).const_mul e).const_add (ψ x)
  have eqn : HasDerivAt (P ∘ f) (deriv P (ψ x) * e) 0 :=
    dp.hasDerivAt.comp_of_eq 0 df (by simp [f])
  have m := ((slope P pm).derivWithin (uniqueDiffOn_Ici 0 0 left_mem_Ici)).symm.trans
    (eqn.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 left_mem_Ici))
  have cn := ax.ratio
  have en := ax.side
  rw [div_eq_iff (by positivity : 2*c ≠ 0)] at m
  apply mul_left_cancel₀ en
  linarith

/-- Neither differentiability nor prior choice of a pairing profile is needed for
the zero-order axis source. The two coefficients are normalized pressure and pairing
slopes whenever smooth profiles are used. -/
theorem At.axis_source (atF : At Ω u c q F z) (he : Equilibrium Ω B p)
    (ax : Axis Ω B u p ψ c q K lam e) (hz : grad ψ (F z) = 0) :
    col F S z = magnetic B q F z ∧ M F z = I B q F z ∧ beta B q F S z = 1 ∧
    transverseCurl B q F z =
      -M F z * ((K-lam)/2) - I B q F z * (-(lam+K)/2) := by
  obtain ⟨hs,uc,j,_⟩ := ax.data _ (subset_closure atF.inside) hz
  have cn := ax.ratio
  have qp := ax.speed
  have t : col F S z = magnetic B q F z := by
    rw [atF.velocity,uc,smul_smul,show (c*q)⁻¹*c = q⁻¹ by field_simp]
    rfl
  have mi : M F z = I B q F z := by unfold M I; rw [t]
  refine ⟨t,mi,?_,?_⟩
  · unfold beta
    rw [t]
    unfold magnetic
    rw [dotProduct_smul,smul_eq_mul,show B (F z) ⬝ᵥ B (F z) = q^2 from hs]
    field_simp
    ring
  · rw [atF.curl_current he,j,mi]
    unfold I magnetic
    simp only [smul_dotProduct,smul_eq_mul]
    ring

/-- The measured constant K also fixes the pairing derivative for any genuine C¹
representative, with no division by the axial volume. -/
theorem At.axis_pairing_slope (atF : At Ω u c q F z) (ho : Domain Ω)
    (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ax : Axis Ω B u p ψ c q K lam e) (hz : grad ψ (F z) = 0)
    {P C : ℝ → ℝ} (pm : ∀ y ∈ closure Ω, p y = P (ψ y))
    (cm : (fun y => u y ⬝ᵥ B y) =ᶠ[𝓝[Ω] F z] C ∘ ψ)
    (ps : ContDiffAt ℝ 1 P (ψ (F z))) (cs : ContDiffAt ℝ 1 C (ψ (F z))) :
    deriv C (ψ (F z)) = -(lam+K)/2 := by
  have hx := subset_closure atF.inside
  have pm' : p =ᶠ[𝓝[Ω] F z] P ∘ ψ := by
    filter_upwards [self_mem_nhdsWithin] with y hy using pm y (subset_closure hy)
  obtain ⟨_,uc,j,_⟩ := ax.data _ hx hz
  have jr := profile_current_on_closure ho he hq hx pm' cm ps cs
  rw [j,uc,smul_smul,← sub_smul] at jr
  have eqn := smul_left_injective ℝ (he.nonzero _ hx) jr
  have kp := ax.pressure_slope hx hz pm (ps.differentiableAt le_rfl)
  linarith

private theorem volume_column (L : Z →L[ℝ] V) (v : Z) :
    L v ⬝ᵥ (L X ×₃ L Y) = v.1 * (L S ⬝ᵥ (L X ×₃ L Y)) := by
  have expand : v = v.1 • S + v.2.1 • X + v.2.2 • Y := by
    ext <;> simp [S,X,Y]
  conv_lhs => rw [expand]
  simp only [map_add,map_smul,add_dotProduct,smul_dotProduct,smul_eq_mul,dot_self_cross,
    dot_cross_self,mul_zero,add_zero]

private theorem clock_forms {G : Z → V} (sm : ContDiffAt ℝ 2 G (clock c q z)) {v : Z}
    (push : fderiv ℝ G (clock c q z) v = B (G (clock c q z))) :
    M (G ∘ clock c q) z = (c*q)⁻¹ * generatorChartVolume G (clock c q z) ∧
    I B q (G ∘ clock c q) z = q⁻¹ * (v.1 * generatorChartVolume G (clock c q z)) ∧
    ∀ d : Z, beta B q (G ∘ clock c q) d z = beta B q G (clock c q d) (clock c q z) := by
  have sx : clock c q X = X := by simp [X,clock_apply]
  have sy : clock c q Y = Y := by simp [Y,clock_apply]
  refine ⟨?_,?_,?_⟩
  · unfold M
    rw [clock_col sm,clock_col sm,clock_col sm,sx,sy,
      show clock c q S = (c*q)⁻¹ • S by simp [S,clock_apply]]
    unfold col
    rw [map_smul,smul_dotProduct,smul_eq_mul]
    rfl
  · unfold I magnetic
    rw [clock_col sm,clock_col sm,sx,sy,Function.comp_apply,← push,smul_dotProduct,smul_eq_mul]
    exact congrArg (fun r : ℝ => q⁻¹*r) (volume_column _ _)
  · intro d
    unfold beta
    rw [clock_col sm]
    rfl

/-- A real return tube with time already scaled to arclength on the axis.
The two disk labels here are the original magnetic observations. They need
not yet be Morse labels. A negative signed return time is allowed. -/
structure Tube (Ω : Set V) (B u : Target.Field) (ψ : Scalar) (c q : ℝ)
    (J : Set ℝ) (r T : ℝ) (F : Z → V) : Prop where
  openTime : IsOpen J
  convexTime : Convex ℝ J
  initial : 0 ∈ J
  radius : 0 < r
  time : T ∈ J
  distinct : T ≠ 0
  seam : ∀ w ∈ Metric.ball 0 r, F (T,w) = F (0,w)
  cover : {x ∈ closure Ω | grad ψ x = 0} = (fun s => F (s,0)) '' J
  regular : ∀ z ∈ J ×ˢ Metric.ball 0 r, At Ω u c q F z ∧
    ContDiffAt ℝ ∞ F z ∧ Function.Bijective (fderiv ℝ F z) ∧
    (strength B (F z) - q^2, alongB B (F z)) = z.2 ∧
    M F z = M F (0,z.2) ∧ I B q F z = I B q F (0,z.2) ∧
    ∀ d : Z, beta B q F d z = beta B q F d (0,z.2)

/-- Existence on the original domain. The axial speed comes from the magnetic
geometry, and the orientation of the return parameter follows the sign of c. -/
theorem Axis.tube (ax : Axis Ω B u p ψ c q K lam e)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ (J : Set ℝ) (r T : ℝ) (F : Z → V), Tube Ω B u ψ c q J r T F := by
  obtain ⟨J,r,T,H,G,rp,tp,tj,_,patch,smooth,axis,seam,_,facts⟩ :=
    strongQS_axis_flow_tensor_invariants ho he hq
  let D := Metric.ball (0:ℝ × ℝ) r
  let f := fun s : ℝ => (c*q)⁻¹*s
  let L := f ⁻¹' J
  let F := G ∘ clock c q
  have nz := mul_ne_zero ax.ratio ax.speed.ne'
  have undo (s : ℝ) : f (c*q*s) = s := by unfold f; rw [← mul_assoc,inv_mul_cancel₀ nz,one_mul]
  have zJ := patch.zeroMem
  have zD : (0 : ℝ × ℝ) ∈ D := Metric.mem_ball_self rp
  have zL : 0 ∈ L := show f 0 ∈ J by simpa [f] using zJ
  have cov : ∀ s ∈ J, c*q*s ∈ L := fun s hs => show f (c*q*s) ∈ J by rwa [undo]
  have scale (s : ℝ) (w : ℝ × ℝ) : F (c*q*s,w) = G (s,w) := by
    change G (f (c*q*s),w) = G (s,w)
    rw [undo]
  have init (w : ℝ × ℝ) : F (0,w) = G (0,w) := by simpa using scale 0 w
  have sq : H = q^2 := by
    have mem : G (0,0) ∈ {x ∈ closure Ω | grad ψ x = 0} := axis.symm.subset ⟨0,zJ,rfl⟩
    have hs := (ax.data _ mem.1 mem.2).1
    have obs := congrArg Prod.fst (facts (0,0) ⟨zJ,zD⟩).2.1
    change strength B (G (0,0)) - H = 0 at obs
    linarith
  refine ⟨L,r,c*q*T,F,patch.timeOpen.preimage (show Continuous f by unfold f; fun_prop),
    ?_,zL,rp,cov T tj,mul_ne_zero nz tp.ne',?_,?_,?_⟩
  · intro s hs t ht a b ha hb hab
    change f (a • s + b • t) ∈ J
    have aff : f (a • s + b • t) = a • f s + b • f t := by
      simp only [f,smul_eq_mul]
      ring
    rw [aff]
    exact patch.timeConvex hs ht ha hb hab
  · intro w hw
    rw [scale,init,seam w hw]
  · rw [axis]
    apply Set.Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩
      exact ⟨_,cov s hs,scale s 0⟩
    · rintro _ ⟨s,hs,rfl⟩
      exact ⟨f s,hs,rfl⟩
  · intro z hz
    have hzG : clock c q z ∈ J ×ˢ D := ⟨hz.1,hz.2⟩
    have hz₀ : clock c q (0,z.2) ∈ J ×ˢ D := ⟨zL,hz.2⟩
    have zero : clock c q (0,z.2) = (0,z.2) := by simp [clock_apply]
    have sm := patch.regular _ hzG
    have sm₀ := patch.regular _ hz₀
    obtain ⟨bij,obs,vol,push,be⟩ := facts _ hzG
    obtain ⟨_,_,_,push₀,_⟩ := facts _ hz₀
    have df := sm.differentiableAt (by norm_num)
    have full := smooth.contDiffAt ((patch.timeOpen.prod patch.labelsOpen).mem_nhds hzG)
    obtain ⟨mv,iv,bv⟩ := clock_forms sm push
    obtain ⟨m₀,i₀,b₀⟩ := clock_forms sm₀ push₀
    refine ⟨clock_at patch ax.ratio ax.speed hzG, full.comp z (clock c q).contDiff.contDiffAt,
      ?_,?_,?_,?_,?_⟩
    · unfold F
      rw [(df.hasFDerivAt.comp z (clock c q).hasFDerivAt).fderiv]
      exact bij.comp (clock_bijective ax.ratio ax.speed)
    · rw [← sq]
      exact obs
    · unfold F
      rw [mv,m₀,vol,zero]
      rfl
    · unfold F
      rw [iv,i₀,vol,zero]
      rfl
    · intro d
      unfold F
      rw [bv d,b₀ d,zero]
      unfold beta col
      rw [be]
      rfl

theorem physical_tube (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ (c q K lam e : ℝ) (J : Set ℝ) (r T : ℝ) (F : Z → V),
      Axis Ω B u p ψ c q K lam e ∧ Tube Ω B u ψ c q J r T F := by
  obtain ⟨c,q,K,lam,e,ax⟩ := physical_axis ho he hq
  obtain ⟨J,r,T,F,tp⟩ := ax.tube ho he hq
  exact ⟨c,q,K,lam,e,J,r,T,F,ax,tp⟩

open QSR.AxisData QSR.VacuumRank
variable {J : Set ℝ} {r T a b : ℝ}

private theorem resolve (B g j v : V) :
    (B ⬝ᵥ (g ×₃ j)) • v =
      (v ⬝ᵥ B) • (g ×₃ j) + (v ⬝ᵥ g) • (j ×₃ B) + (v ⬝ᵥ j) • (B ×₃ g) := by
  funext i
  fin_cases i <;> simp [dotProduct,cross_apply,Fin.sum_univ_three] <;> ring

private theorem recover_label (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (fr : FirstFrame Ω B u ψ (q^2) a b) (hx : x ∈ Ω) (hz : grad ψ x = 0)
    (qp : 0 < q) (v : V) (l n : ℝ)
    (normal : B x ⬝ᵥ v = 0)
    (dh : fderiv ℝ (strength B) x v = 2*q^2*l)
    (dj : fderiv ℝ (alongB B) x v = (2*q^2*q)*(-a*n)) :
    v = label B x l n := by
  let g := grad (strength B) x
  let j := grad (alongB B) x
  let E := label B x l n
  obtain ⟨eh,ej,_⟩ := fr.rows x (subset_closure hx) hz l n
  rw [div_eq_iff (by positivity : 2*q^2 ≠ 0)] at eh
  rw [Real.sqrt_sq qp.le,div_eq_iff (by positivity : 2*q^2*q ≠ 0)] at ej
  have bg : B x ⬝ᵥ g = 0 :=
    (eval_grad _ _ _).trans (QSR.GermFlux.axis_observations ho he hq hx hz).1
  have bn : B x ⬝ᵥ E = 0 := by
    simp only [E,label,dotProduct_smul,dotProduct_add,dot_self_cross,show B x ⬝ᵥ grad (strength B) x = 0 from bg,
      smul_zero,add_zero]
  have vg : (v-E) ⬝ᵥ g = 0 := by
    unfold g E
    rw [sub_dotProduct,eval_grad,eval_grad,dh,eh,mul_comm,sub_self]
  have vj : (v-E) ⬝ᵥ j = 0 := by
    unfold j E
    rw [sub_dotProduct,eval_grad,eval_grad,dj,ej,mul_comm,sub_self]
  have vb : (v-E) ⬝ᵥ B x = 0 := by
    rw [dotProduct_comm,dotProduct_sub,normal,bn,sub_self]
  have d := resolve (B x) g j (v-E)
  rw [vg,vj,vb,zero_smul,zero_smul,zero_smul,add_zero,add_zero] at d
  exact sub_eq_zero.mp ((smul_eq_zero.mp d).resolve_left
    (strongQS_axis_rank ho he hq (subset_closure hx) hz))

/-- In the genuine tube, the two observation differentials recover exactly the
last two components of a tangent vector. -/
theorem Tube.dlabels (tube : Tube Ω B u ψ c q J r T F) (he : Equilibrium Ω B p)
    (mem : z ∈ J ×ˢ Metric.ball 0 r) (d : Z) :
    fderiv ℝ (strength B) (F z) (col F d z) = d.2.1 ∧
    fderiv ℝ (alongB B) (F z) (col F d z) = d.2.2 := by
  have atF := (tube.regular _ mem).1
  have rg := data_smooth (smoothAt_of_near he.smoothB (subset_closure atF.inside))
  have df := (atF.smooth.differentiableAt (by norm_num)).hasFDerivAt
  have dh := ((rg.1.differentiableAt (by simp)).hasFDerivAt.comp z df).sub_const (q^2)
  have dj := (rg.2.1.differentiableAt (by simp)).hasFDerivAt.comp z df
  let m := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  have eqn : (fun y => (strength B (F y) - q^2, alongB B (F y))) =ᶠ[𝓝 z] m := by
    filter_upwards [(tube.openTime.prod Metric.isOpen_ball).mem_nhds mem] with y hy
    exact (tube.regular y hy).2.2.2.1
  have key := DFunLike.congr_fun ((dh.prodMk dj).unique (m.hasFDerivAt.congr_of_eventuallyEq eqn)) d
  exact ⟨congrArg Prod.fst key,congrArg Prod.snd key⟩

/-- Relabel using the measured first-order observations. The linear time shift
subtracts the two tangential components measured at the center of the initial disk. -/
def lift (q a : ℝ) : Z →L[ℝ] Z :=
  let l := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let n := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  (0 : Z →L[ℝ] ℝ).prod (((2*q^2) • l).prod ((2*q^2*q*(-a)) • n))

def adapt (B : Target.Field) (q a : ℝ) (F : Z → V) : Z →L[ℝ] Z :=
  let corr := q⁻¹ • ((dotCLM (B (F 0))).comp ((fderiv ℝ F 0).comp (lift q a)))
  let s := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  lift q a + (s - corr).smulRight S

theorem adapt_apply (B : Target.Field) (q a : ℝ) (F : Z → V) (d : Z) :
    adapt B q a F d = lift q a d + (d.1 - beta B q F (lift q a d) 0) • S := by
  unfold adapt beta
  rw [div_eq_mul_inv,mul_comm]
  rfl

theorem adapt_center (B : Target.Field) (q a : ℝ) (F : Z → V) (s : ℝ) :
    adapt B q a F (s,0) = (s,0) := by
  have l : lift q a (s,0) = 0 := by ext <;> simp [lift]
  rw [adapt_apply,l]
  ext <;> simp [beta,col,S]

private theorem adapt_col {s : ℝ} (sm : ContDiffAt ℝ 2 F (s,0)) (B : Target.Field) (q a : ℝ) (d : Z) :
    col (F ∘ adapt B q a F) d (s,0) = col F (adapt B q a F d) (s,0) := by
  let L := adapt B q a F
  have fix : L (s,0) = (s,0) := adapt_center _ _ _ _ _
  have ds : DifferentiableAt ℝ F (L (s,0)) := fix.symm ▸ sm.differentiableAt (by norm_num)
  have key : col (F ∘ L) d (s,0) = col F (L d) (L (s,0)) :=
    DFunLike.congr_fun (ds.hasFDerivAt.comp (s,0) L.hasFDerivAt).fderiv d
  rw [fix] at key
  exact key

theorem Tube.adapted_columns (tube : Tube Ω B u ψ c q J r T F)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ax : Axis Ω B u p ψ c q K lam e) (fr : FirstFrame Ω B u ψ (q^2) a b)
    {s : ℝ} (hs : s ∈ J) :
    At Ω u c q (F ∘ adapt B q a F) (s,0) ∧
    ∀ l n : ℝ, col (F ∘ adapt B q a F) (0,l,n) (s,0) = label B (F (s,0)) l n := by
  have mem : (s,(0:ℝ × ℝ)) ∈ J ×ˢ Metric.ball 0 r := ⟨hs,Metric.mem_ball_self tube.radius⟩
  obtain ⟨atF,_,_,_,_,_,inv⟩ := tube.regular _ mem
  have hz : grad ψ (F (s,0)) = 0 := (tube.cover.symm.subset ⟨s,hs,rfl⟩).2
  have bs := (atF.axis_source he ax hz).2.2.1
  have fix : adapt B q a F (s,0) = (s,0) := adapt_center _ _ _ _ _
  constructor
  · refine ⟨ax.speed,ax.ratio,?_,?_,?_⟩
    · rw [Function.comp_apply,fix]; exact atF.inside
    · exact (show ContDiffAt ℝ 2 F (adapt B q a F (s,0)) from fix.symm ▸ atF.smooth).comp _
        (adapt B q a F).contDiff.contDiffAt
    · rw [adapt_col atF.smooth,Function.comp_apply,fix,show adapt B q a F S = S from adapt_center _ _ _ _ 1]
      exact atF.velocity
  · intro l n
    rw [adapt_col atF.smooth]
    let d : Z := (0,l,n)
    let v := lift q a d
    have ve : beta B q F v (s,0) = beta B q F v 0 := inv v
    have normal : B (F (s,0)) ⬝ᵥ col F (adapt B q a F d) (s,0) = 0 := by
      rw [adapt_apply]
      change B (F (s,0)) ⬝ᵥ fderiv ℝ F (s,0) (v + ((0:ℝ) - beta B q F v 0) • S) = 0
      rw [map_add,map_smul,dotProduct_add,dotProduct_smul,smul_eq_mul,← ve]
      unfold beta col at bs ⊢
      rw [div_eq_iff ax.speed.ne',one_mul] at bs
      rw [bs,zero_sub,neg_mul,div_mul_cancel₀ _ ax.speed.ne',add_neg_cancel]
    obtain ⟨dh,dj⟩ := tube.dlabels he mem (adapt B q a F d)
    apply recover_label ho he hq fr atF.inside hz ax.speed _ l n normal
    · rw [dh,adapt_apply]
      simp [d,lift,S]
    · rw [dj,adapt_apply]
      simp [d,lift,S,mul_assoc]

private theorem oriented_label (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ax : Axis Ω B u p ψ c q K lam e) (hx : x ∈ Ω) (hz : grad ψ x = 0) :
    (q⁻¹ • B x) ⬝ᵥ (label B x 1 0 ×₃ label B x 0 1) = 1 := by
  let g := grad (strength B) x
  let k := curvature B x
  let N := (cartLength g)⁻¹ • g
  let H := (cartLength (B x) * cartLength g)⁻¹ • (B x ×₃ g)
  have qp := ax.speed
  have bb : B x ⬝ᵥ B x = q^2 := (ax.data _ (subset_closure hx) hz).1
  have bg : B x ⬝ᵥ g = 0 :=
    (eval_grad _ _ _).trans (QSR.GermFlux.axis_observations ho he hq hx hz).1
  have kp : 0 < k := (strongQS_axis_shear_from_field ho he hq (subset_closure hx) hz).1
  have lg : cartLength g ≠ 0 := by
    intro h
    apply kp.ne'
    change cartLength g / _ = 0
    rw [h,zero_div]
  have sq : cartLength g ^ 2 = g ⬝ᵥ g :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have len : cartLength (B x) = q := (congrArg Real.sqrt bb).trans (Real.sqrt_sq qp.le)
  have area : B x ⬝ᵥ (N ×₃ H) = q := by
    rw [← triple_product_permutation H (B x) N]
    unfold H N
    rw [map_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,cross_dot_cross,
      bg,bb,← sq,len]
    field_simp
    ring
  change (q⁻¹ • B x) ⬝ᵥ ((1:ℝ) • (k⁻¹ • N + (k*magneticAxisShear B x) • H) + (0:ℝ) • (k • H)) ×₃
    ((0:ℝ) • (k⁻¹ • N + (k*magneticAxisShear B x) • H) + (1:ℝ) • (k • H)) = 1
  simp only [one_smul,zero_smul,add_zero,zero_add,LinearMap.map_add₂,LinearMap.map_smul₂,
    map_smul,LinearMap.add_apply,LinearMap.smul_apply,cross_self,smul_zero,dotProduct_smul,
    smul_dotProduct,smul_eq_mul,area]
  field_simp

theorem Tube.adapted_flow (tube : Tube Ω B u ψ c q J r T F) (a : ℝ)
    (mem : adapt B q a F z ∈ J ×ˢ Metric.ball 0 r) :
    At Ω u c q (F ∘ adapt B q a F) z ∧ ContDiffAt ℝ ∞ (F ∘ adapt B q a F) z := by
  obtain ⟨atF,sm,_⟩ := tube.regular _ mem
  let L := adapt B q a F
  have df := atF.smooth.differentiableAt (by norm_num)
  refine ⟨⟨atF.speed,atF.ratio,atF.inside,atF.smooth.comp z L.contDiff.contDiffAt,?_⟩,
    sm.comp z L.contDiff.contDiffAt⟩
  have key : col (F ∘ L) S z = col F (L S) (L z) :=
    DFunLike.congr_fun (df.hasFDerivAt.comp z L.hasFDerivAt).fderiv S
  rw [show L S = S from adapt_center _ _ _ _ 1] at key
  exact key.trans atF.velocity

/-- At every center of the rescaled and linearly relabeled tube, the signed volume
and the magnetic axial minor are both +1. -/
theorem Tube.adapted_axis (tube : Tube Ω B u ψ c q J r T F)
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (ax : Axis Ω B u p ψ c q K lam e) (fr : FirstFrame Ω B u ψ (q^2) a b)
    {s : ℝ} (hs : s ∈ J) :
    let G := F ∘ adapt B q a F
    M G (s,0) = 1 ∧ I B q G (s,0) = 1 ∧ beta B q G S (s,0) = 1 ∧
    transverseCurl B q G (s,0) = lam := by
  intro G
  have mem : (s,(0:ℝ × ℝ)) ∈ J ×ˢ Metric.ball 0 r := ⟨hs,Metric.mem_ball_self tube.radius⟩
  have inside := (tube.regular _ mem).1.inside
  have hz : grad ψ (F (s,0)) = 0 := (tube.cover.symm.subset ⟨s,hs,rfl⟩).2
  have fixed : G (s,0) = F (s,0) := congrArg F (adapt_center _ _ _ _ _)
  obtain ⟨atG,cols⟩ := tube.adapted_columns ho he hq ax fr hs
  have crit : grad ψ (G (s,0)) = 0 := by rw [fixed,hz]
  obtain ⟨_,mi,be,src⟩ := atG.axis_source he ax crit
  have iv : I B q G (s,0) = 1 := by
    have ex : col G X (s,0) = label B (F (s,0)) 1 0 := cols 1 0
    have ey : col G Y (s,0) = label B (F (s,0)) 0 1 := cols 0 1
    unfold I magnetic
    rw [fixed,ex,ey]
    exact oriented_label ho he hq ax inside hz
  refine ⟨mi.trans iv,iv,be,src.trans ?_⟩
  change -M G (s,0)*_ - I B q G (s,0)*_ = lam
  rw [mi,iv]
  ring

/-- These data exist unconditionally for the actual strong input. This statement
stops before the nonlinear Morse and higher-order radial gauge choices. -/
theorem calibrated_tube (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ (c q a b K lam e : ℝ) (J : Set ℝ) (r T : ℝ) (F : Z → V),
      Axis Ω B u p ψ c q K lam e ∧ Tube Ω B u ψ c q J r T F ∧
      AxisLaws Ω B ψ (q^2) a b lam ∧ FirstFrame Ω B u ψ (q^2) a b ∧
      ∀ s ∈ J, let G := F ∘ adapt B q a F
        (∀ l n : ℝ, col G (0,l,n) (s,0) = label B (F (s,0)) l n) ∧
        M G (s,0) = 1 ∧ I B q G (s,0) = 1 ∧ beta B q G S (s,0) = 1 ∧
        transverseCurl B q G (s,0) = lam := by
  obtain ⟨c,q,K,lam,e,J,r,T,F,ax,tube⟩ := physical_tube ho he hq
  obtain ⟨h,a,b,l,laws,fr⟩ := uniform_frame ho he hq
  have mem : F (0,0) ∈ {y ∈ closure Ω | grad ψ y = 0} :=
    tube.cover.symm.subset ⟨0,tube.initial,rfl⟩
  obtain ⟨rfl',m⟩ := ax.matches laws mem.1 mem.2
  rw [rfl',m] at laws
  rw [rfl'] at fr
  exact ⟨c,q,a,b,K,lam,e,J,r,T,F,ax,tube,laws,fr,
    fun _ hs => ⟨(tube.adapted_columns ho he hq ax fr hs).2,tube.adapted_axis ho he hq ax fr hs⟩⟩

#print axioms At.dflux
#print axioms At.decomposition
#print axioms At.curl_current
#print axioms dmorse
#print axioms At.magnetic_equation
#print axioms At.curl_split
#print axioms At.profile_rates
#print axioms At.profile_equations
#print axioms At.regular_source
#print axioms clock_apply
#print axioms clock_bijective
#print axioms clock_col
#print axioms clock_at
#print axioms physical_axis
#print axioms Axis.matches
#print axioms Axis.pressure_slope
#print axioms At.axis_source
#print axioms At.axis_pairing_slope
#print axioms Axis.tube
#print axioms physical_tube
#print axioms Tube.dlabels
#print axioms adapt_apply
#print axioms adapt_center
#print axioms Tube.adapted_columns
#print axioms Tube.adapted_flow
#print axioms Tube.adapted_axis
#print axioms calibrated_tube

end QSR.Physical
