import QSR.RegularFluxRotation
import QSR.VacuumRank
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A one-dimensional obstruction to a compact purely meridional interface.
The logarithmic radial velocity eliminates the signed-area hypothesis. -/
noncomputable section
namespace QSR.TokamakMeridionalObstruction
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation Set Filter Matrix
open scoped Topology ContDiff
open private total_pressure_grad from QSR.Rotation
open private derivative_on_level from QSR.RegularFluxRotation

theorem logarithmic_radial_derivative {R Z U : ℝ → ℝ} {s c Vz : ℝ}
    (rp : 0<R s) (dr : HasDerivAt R (U s) s) (dz : HasDerivAt Z Vz s)
    (du : HasDerivAt U (-c*R s*Vz) s) :
    HasDerivAt (fun t => U t/R t+c*Z t) (-(U s/R s)^2) s := by
  convert (du.div dr rp.ne').add (dz.const_mul c) using 1
  field_simp
  ring

/-- A regular closed meridian of positive radius cannot have signed curvature
cR. Only the radial acceleration equation is needed; c may even be zero.
The endpoint matching is exactly closure of position and radial velocity. -/
theorem no_closed_meridional_acceleration {R Z U W : ℝ → ℝ} {b c : ℝ}
    (bp : 0<b) (rp : ∀ t∈Icc 0 b, 0<R t) (dr : ∀ t∈Icc 0 b, HasDerivAt R (U t) t)
    (dz : ∀ t∈Icc 0 b, HasDerivAt Z (W t) t)
    (du : ∀ t∈Icc 0 b, HasDerivAt U (-c*R t*W t) t)
    (endR : R 0=R b) (endU : U 0=U b) (endZ : Z 0=Z b)
    (regular : ∀ t∈Ioo 0 b, U t≠0 ∨ W t≠0) : False := by
  let F := fun t=>U t/R t+c*Z t
  have der (t : ℝ) (ht : t∈Icc 0 b) : HasDerivAt F (-(U t/R t)^2) t :=
    logarithmic_radial_derivative (rp t ht) (dr t ht) (dz t ht) (du t ht)
  have descending : AntitoneOn F (Icc 0 b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b) (fun t ht=>(der t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(der t (interior_subset ht)).hasDerivWithinAt) (fun _ _=>neg_nonpos.mpr (sq_nonneg _))
  have same : F 0=F b := by simp only [F,endR,endU,endZ]
  have constant (t : ℝ) (ht : t∈Icc 0 b) : F t=F 0 :=
    le_antisymm (descending (left_mem_Icc.mpr bp.le) ht ht.1)
      (same ▸ descending ht (right_mem_Icc.mpr bp.le) ht.2)
  obtain ⟨t,ht,zt⟩ := exists_hasDerivAt_eq_zero bp (fun s hs=>(dz s hs).continuousAt.continuousWithinAt)
    endZ (fun s hs=>dz s (Ioo_subset_Icc_self hs))
  have loc : F =ᶠ[𝓝 t] fun _=>F 0 :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs=>constant s (Ioo_subset_Icc_self hs)
  have eqn := ((der t (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq loc.symm).unique (hasDerivAt_const t (F 0))
  have q : U t/R t=0 := by nlinarith only [eqn]
  exact (regular t ht).elim (fun h=>h ((div_eq_zero_iff.mp q).resolve_right (rp t (Ioo_subset_Icc_self ht)).ne'))
    (fun h=>h zt)


/-- Squared radius, absolute axial height and their magnetic derivatives are
written without choosing a meridional slice. The logarithmic velocity is
B(log R). All definitions use the same fixed unit axis a. -/
def height (a o : V) (x : V) := a ⬝ᵥ (x-o)
def radiusSq (a o : V) (x : V) := (x-o) ⬝ᵥ (x-o) - height a o x ^ 2
def axialSpeed (a : V) (B : Field) (x : V) := a ⬝ᵥ B x
def radialMomentum (a o : V) (B : Field) (x : V) :=
  (x-o) ⬝ᵥ B x-height a o x*axialSpeed a B x
def logarithmicSpeed (a o : V) (B : Field) (x : V) :=
  radialMomentum a o B x/radiusSq a o x

private theorem gram_identity (a w b : V) :
    ((w ⬝ᵥ w)-(a ⬝ᵥ w)^2)*((b ⬝ᵥ b)-(a ⬝ᵥ b)^2)-
      ((w ⬝ᵥ b)-(a ⬝ᵥ w)*(a ⬝ᵥ b))^2 =
    (b ⬝ᵥ (a ×₃ w))^2+(1-a ⬝ᵥ a)*((w ⬝ᵥ w)*(b ⬝ᵥ b)-(w ⬝ᵥ b)^2) := by
  simp [dotProduct,cross_apply,Fin.sum_univ_three]
  ring

private theorem heightJet (a o : V) {γ : ℝ → V} {v : V} {t : ℝ} (d : HasDerivAt γ v t) :
    HasDerivAt (height a o ∘ γ) (a ⬝ᵥ v) t := (dotCLM a).hasFDerivAt.comp_hasDerivAt _ (d.sub_const o)

private theorem meridional_energy {a o x : V} {B : Field} (unit : a ⬝ᵥ a=1)
    (mer : B x ⬝ᵥ K a o x=0) :
    radiusSq a o x*((B x ⬝ᵥ B x)-(axialSpeed a B x)^2)=(radialMomentum a o B x)^2 := by
  have e := gram_identity a (x-o) (B x)
  change B x ⬝ᵥ (a ×₃ (x-o))=0 at mer
  rw [unit,mer] at e
  simp only [radiusSq,radialMomentum,height,axialSpeed]
  linarith

private theorem vector_triple (a b c : V) : a ×₃ (b ×₃ c) = (a ⬝ᵥ c) • b - (a ⬝ᵥ b) • c := by
  funext i
  fin_cases i <;> simp [cross_apply,dotProduct,Fin.sum_univ_three] <;> ring

/-- Along any path tangent to the real B at one point, the quasistatic
acceleration determines both the axial velocity and the logarithmic radius jet. -/
theorem physical_meridional_jets {a o : V} {B : Field} {γ : ℝ → V} {t c : ℝ}
    (unit : a ⬝ᵥ a=1) (dg : HasDerivAt γ (B (γ t)) t)
    (db : DifferentiableAt ℝ B (γ t)) (rpos : 0<radiusSq a o (γ t))
    (mer : B (γ t) ⬝ᵥ K a o (γ t)=0)
    (acc : fderiv ℝ B (γ t) (B (γ t))=c • (B (γ t) ×₃ K a o (γ t))) :
    let v := logarithmicSpeed a o B; let b := axialSpeed a B; let z := height a o
    HasDerivAt (fun s=>v (γ s)+c*z (γ s)) (-(v (γ t))^2) t ∧
      HasDerivAt (fun s=>z (γ s)*b (γ s)) ((b (γ t))^2+(c*z (γ t)*radiusSq a o (γ t))*v (γ t)) t := by
  intro v b z
  let x := γ t
  let D := radiusSq a o x
  let m := radialMomentum a o B x
  let w := x-o
  let u := B x
  have wn : 0<D := rpos
  have dx := heightJet a o dg
  have dy := db.hasFDerivAt.comp_hasDerivAt t dg
  have db' : HasDerivAt (b ∘ γ) (c*m) t := by
    have e := (dotCLM a).hasFDerivAt.comp_hasDerivAt t dy
    change HasDerivAt (b ∘ γ) (a ⬝ᵥ fderiv ℝ B (γ t) (B (γ t))) t at e
    rw [acc,K,vector_triple,dotProduct_smul,dotProduct_sub,dotProduct_smul,dotProduct_smul,unit] at e
    convert e using 1
    simp only [m,radialMomentum,height,axialSpeed,x,smul_eq_mul,mul_one]
    rw [dotProduct_comm (B (γ t)) (γ t-o),dotProduct_comm (B (γ t)) a]
    ring
  have dD : HasDerivAt (radiusSq a o ∘ γ) (2*m) t := by
    have e := (dotCLM.hasDerivAt_of_bilinear (dg.sub_const o) (dg.sub_const o)).sub (dx.pow 2)
    change HasDerivAt (radiusSq a o ∘ γ) (w ⬝ᵥ u + u ⬝ᵥ w-2*(z x)^1*(a ⬝ᵥ u)) t at e
    convert e using 1
    change 2*(w ⬝ᵥ u - z x*(a ⬝ᵥ u))=_
    rw [dotProduct_comm u w]; ring
  have dm : HasDerivAt (radialMomentum a o B ∘ γ) ((u ⬝ᵥ u)-(b x)^2-c*D*b x) t := by
    have e := (dotCLM.hasDerivAt_of_bilinear (dg.sub_const o) dy).sub (dx.mul db')
    change HasDerivAt (radialMomentum a o B ∘ γ)
      ((γ t-o) ⬝ᵥ fderiv ℝ B (γ t) (B (γ t)) + (u ⬝ᵥ u) - ((a ⬝ᵥ u)*b x+z x*(c*m))) t at e
    rw [acc,K,vector_triple,dotProduct_smul,dotProduct_sub,dotProduct_smul,dotProduct_smul] at e
    convert e using 1
    change (u ⬝ᵥ u)-(a ⬝ᵥ u)^2-c*((w ⬝ᵥ w)-(a ⬝ᵥ w)^2)*(a ⬝ᵥ u)=
      c*((u ⬝ᵥ w)*(w ⬝ᵥ a)-(u ⬝ᵥ a)*(w ⬝ᵥ w))+(u ⬝ᵥ u)-
      ((a ⬝ᵥ u)*(a ⬝ᵥ u)+(a ⬝ᵥ w)*(c*((w ⬝ᵥ u)-(a ⬝ᵥ w)*(a ⬝ᵥ u))))
    rw [dotProduct_comm u w,dotProduct_comm w a,dotProduct_comm u a]
    ring
  have gram : D*((u ⬝ᵥ u)-(b x)^2)=m^2 := meridional_energy unit mer
  constructor
  · convert (dm.div dD wn.ne').add (dx.const_mul c) using 1
    change -(m/D)^2=(((u ⬝ᵥ u)-(b x)^2-c*D*b x)*D-m*(2*m))/D^2+c*b x
    field_simp
    nlinarith only [gram]
  · convert dx.mul db' using 1
    change (b x)^2+c*z x*D*(m/D)=b x*b x+z x*(c*m)
    field_simp; ring

private theorem physical_smooth {a o : V} {B : Field} {x : V}
    (sm : ContDiffAt ℝ ∞ B x) (nz : radiusSq a o x≠0) :
    ContDiffAt ℝ ∞ (height a o) x ∧ ContDiffAt ℝ ∞ (axialSpeed a B) x ∧
      ContDiffAt ℝ ∞ (radiusSq a o) x ∧ ContDiffAt ℝ ∞ (logarithmicSpeed a o B) x := by
  have w : ContDiffAt ℝ ∞ (fun y : V=>y-o) x := contDiffAt_id.sub contDiffAt_const
  have z : ContDiffAt ℝ ∞ (height a o) x := (dotCLM a).contDiff.contDiffAt.comp x w
  have b : ContDiffAt ℝ ∞ (axialSpeed a B) x := (dotCLM a).contDiff.contDiffAt.comp x sm
  have D : ContDiffAt ℝ ∞ (radiusSq a o) x := ((dotCLM.contDiff.contDiffAt.comp x w).clm_apply w).sub (z.pow 2)
  have m : ContDiffAt ℝ ∞ (radialMomentum a o B) x := ((dotCLM.contDiff.contDiffAt.comp x w).clm_apply sm).sub (z.mul b)
  exact ⟨z,b,D,m.div D nz⟩

private theorem radial_positive {a o x : V} (unit : a ⬝ᵥ a=1) (nz : K a o x≠0) :
    0<radiusSq a o x := by
  have eqn : radiusSq a o x = K a o x ⬝ᵥ K a o x := by
    rw [K,cross_dot_cross,unit,one_mul,dotProduct_comm (x-o) a]
    change _-(a ⬝ᵥ (x-o))^2=_
    ring
  rw [eqn]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _=>mul_self_nonneg _) (Ne.symm (dotProduct_self_eq_zero.not.mpr nz))

private theorem speed_positive {a o x : V} {B : Field} (unit : a ⬝ᵥ a=1)
    (rp : 0<radiusSq a o x) (nz : B x≠0) (mer : B x ⬝ᵥ K a o x=0) :
    0<(logarithmicSpeed a o B x)^2+(axialSpeed a B x)^2 := by
  have eqn := meridional_energy unit mer
  have st : 0<B x ⬝ᵥ B x :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _=>mul_self_nonneg _) (Ne.symm (dotProduct_self_eq_zero.not.mpr nz))
  apply Classical.byContradiction
  intro reject
  have nonpos := le_of_not_gt reject
  have b : axialSpeed a B x=0 := by nlinarith only [nonpos,sq_nonneg (logarithmicSpeed a o B x)]
  have v : logarithmicSpeed a o B x=0 := by nlinarith only [nonpos,sq_nonneg (axialSpeed a B x)]
  have mz := (div_eq_zero_iff.mp v).resolve_right rp.ne'
  rw [mz,b] at eqn
  nlinarith only [eqn,mul_pos rp st]

private theorem constrained_deriv_zero {F ψ : Scalar} {x b : V} (fs : ContDiffAt ℝ ∞ F x)
    (ps : ContDiffAt ℝ ∞ ψ x) (regular : grad ψ x≠0) (tangent : fderiv ℝ ψ x b=0)
    (extrem : IsLocalMinOn F {y | ψ y=ψ x} x) : fderiv ℝ F x b=0 := by
  obtain ⟨k,l,kn,zero⟩ := IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d (Or.inl extrem : IsLocalExtrOn F {y | ψ y=ψ x} x)
    (ps.hasStrictFDerivAt (by simp)) (fs.hasStrictFDerivAt (by simp))
  have dn : fderiv ℝ ψ x≠0 := by
    intro z; apply regular; funext i; simp [grad,z]
  have ln : l≠0 := by
    rintro rfl
    simp only [zero_smul,add_zero] at zero
    have kz := (smul_eq_zero.mp zero).resolve_right dn
    exact kn (by simp [kz])
  have w := DFunLike.congr_fun zero b
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,tangent,mul_zero,
    zero_add,ContinuousLinearMap.zero_apply] at w
  exact (mul_eq_zero.mp w).resolve_left ln

private theorem negative_certificate {v b k m K δ : ℝ} (mp : 0<m) (dp : 0<δ)
    (small : δ≤1/2) (energy : m≤v^2+b^2) (bound : k^2≤K) (budget : δ*K≤m) :
    -(v^2)-δ*(b^2+k*v)<0 := by
  have err := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left bound dp.le) budget) dp.le
  have main := mul_le_mul_of_nonneg_left energy dp.le
  have vv := mul_le_mul_of_nonneg_right small (sq_nonneg v)
  nlinarith only [sq_nonneg (v+δ*k),err,main,vv,mul_pos dp mp]

/-- The compact regular interface is impossible under the actual pointwise
acceleration relation. Only tangency to the original flux is needed; complete
field lines, meridian closure, orientation and enclosed area are unnecessary. -/
theorem no_compact_meridional_first_integral {Ω S : Set V} {B : Field} {p ψ : Scalar} {a o : V} {c : Scalar}
    (he : Equilibrium Ω B p) (flux : Flux Ω B p ψ)
    (compact : IsCompact S) (nonempty : S.Nonempty) (inside : S⊆Ω)
    (level : ∀ x∈S, ∀ᶠ y in 𝓝 x, ψ y=ψ x → y∈S)
    (regular : ∀ x∈S, grad ψ x≠0) (unit : a ⬝ᵥ a=1)
    (offAxis : ∀ x∈S, K a o x≠0) (mer : ∀ x∈S, B x ⬝ᵥ K a o x=0)
    (cs : ∀ x∈S, ContDiffAt ℝ ∞ c x) (first : ∀ x∈S, act B c x=0)
    (acc : ∀ x∈S, fderiv ℝ B x (B x)=c x • (B x ×₃ K a o x)) : False := by
  let z := height a o
  let b := axialSpeed a B
  let D := radiusSq a o
  let v := logarithmicSpeed a o B
  let k := fun x=>c x*z x*D x
  let E := fun x=>(v x)^2+(b x)^2
  have sb (x : V) (hx : x∈S) := smoothAt_of_near he.smoothB (subset_closure (inside hx))
  have pos (x : V) (hx : x∈S) := radial_positive unit (offAxis x hx)
  have sm (x : V) (hx : x∈S) := physical_smooth (sb x hx) (pos x hx).ne'
  have ecs : ContinuousOn E S := fun x hx=>(((sm x hx).2.2.2.pow 2).add ((sm x hx).2.1.pow 2)).continuousAt.continuousWithinAt
  have kcs : ContinuousOn (fun x=>k x^2) S := fun x hx=>((((cs x hx).mul (sm x hx).1).mul (sm x hx).2.2.1).pow 2).continuousAt.continuousWithinAt
  obtain ⟨lo,hlo,least⟩ := compact.exists_isMinOn nonempty ecs
  obtain ⟨hi,hhi,greatest⟩ := compact.exists_isMaxOn nonempty kcs
  let m := E lo
  let K₀ := k hi^2
  have mp : 0<m := speed_positive unit (pos lo hlo) (he.nonzero _ (subset_closure (inside hlo))) (mer lo hlo)
  have kn : 0≤K₀ := sq_nonneg _
  let δ := min (1/2) (m/(1+K₀))
  have dp : 0<δ := lt_min (by norm_num) (by positivity)
  have ds : δ≤1/2 := min_le_left _ _
  have budget : δ*K₀≤m := by
    have v := (le_div_iff₀ (show 0<1+K₀ by linarith)).mp (show δ≤m/(1+K₀) from min_le_right _ _)
    linarith
  let F := fun x => (v x+c x*z x)-δ*(z x*b x)
  have fs (x : V) (hx : x∈S) : ContDiffAt ℝ ∞ F x :=
    ((sm x hx).2.2.2.add ((cs x hx).mul (sm x hx).1)).sub
      (contDiffAt_const.mul ((sm x hx).1.mul (sm x hx).2.1))
  obtain ⟨x,hx,minimal⟩ := compact.exists_isMinOn nonempty (fun y hy=>(fs y hy).continuousAt.continuousWithinAt)
  have minlevel : IsLocalMinOn F {y | ψ y=ψ x} x := by
    change ∀ᶠ y in 𝓝[{y | ψ y=ψ x}] x, F x≤F y
    rw [eventually_nhdsWithin_iff]
    filter_upwards [level x hx] with y h hy
    exact minimal (h hy)
  have ps := smoothAt_of_near flux.smoothFlux (subset_closure (inside hx))
  have tz : fderiv ℝ F x (B x)=0 := constrained_deriv_zero (fs x hx) ps (regular x hx)
    (by rw [← eval_grad,flux.fieldTangent _ (inside hx)]) minlevel
  let γ := fun t : ℝ=>x+t • B x
  have zero : γ 0=x := by simp [γ]
  have ray : HasDerivAt γ (B x) 0 := by
    simpa [γ] using ((hasDerivAt_id (0:ℝ)).smul_const (B x)).const_add x
  obtain ⟨q',zb'⟩ := physical_meridional_jets (γ:=γ) unit (zero.symm ▸ ray)
    (zero.symm ▸ (sb x hx).differentiableAt (by simp)) (zero.symm ▸ pos x hx)
    (zero.symm ▸ mer x hx) (zero.symm ▸ acc x hx)
  have dc := ((zero.symm ▸ (cs x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 ray)
  rw [zero,show fderiv ℝ c x (B x)=0 from first x hx] at dc
  have dz := heightJet a o ray
  have dcvar : HasDerivAt (fun t=>(c (γ t)-c x)*z (γ t)) 0 0 := by
    simpa only [zero,Function.comp_apply,sub_self,zero_mul,add_zero] using (dc.sub_const (c x)).mul dz
  have eqfun : (fun t=>(v (γ t)+(c (γ 0))*z (γ t))+(c (γ t)-c x)*z (γ t)) =
      fun t=>v (γ t)+c (γ t)*z (γ t) := by funext t; rw [zero]; ring
  have trueq := q'.add dcvar
  change HasDerivAt (fun t=>(v (γ t)+c (γ 0)*z (γ t))+(c (γ t)-c x)*z (γ t)) _ _ at trueq
  rw [eqfun,add_zero] at trueq
  have dec := trueq.sub (zb'.const_mul δ)
  have dir := ((zero.symm ▸ (fs x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 ray)
  rw [zero,tz] at dir
  have equal := dec.unique dir
  rw [zero] at equal
  exact (negative_certificate mp dp ds (least hx) (greatest hx) budget).ne equal


theorem equilibrium_total_pressure_acceleration {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (he : Equilibrium Ω B p) (hx : x∈Ω) :
    grad (totalPressure p B) x=(2:ℝ) • fderiv ℝ B x (B x) := by
  have hb := (smoothAt_of_near he.smoothB (subset_closure hx)).differentiableAt (by simp)
  have hp := (smoothAt_of_near he.smoothP (subset_closure hx)).differentiableAt (by simp)
  let H := fun y=>p y+(B y ⬝ᵥ B y)*(1/2)
  have diff : DifferentiableAt ℝ H x := hp.add (((dotCLM.differentiableAt.comp x hb).clm_apply hb).mul_const _)
  have ident : totalPressure p B=fun y=>2*H y := by
    funext y; change 2*p y+(B y ⬝ᵥ B y)=2*(p y+(B y ⬝ᵥ B y)*(1/2)); ring
  rw [ident,← total_pressure_grad hb hp (he.force x hx)]
  funext i
  change fderiv ℝ (fun x=>2*H x) x (basisVec i)=2*fderiv ℝ H x (basisVec i)
  rw [fderiv_const_mul diff]; rfl

/-- Arbitrary rotation speed. The first normal coefficients μ and β are
constant on the whole interface. The original equilibrium gives acceleration,
and the fixed-point theorem gives the missing nonvanishing of the rotation. -/
theorem no_meridional_flux_first_jets {Ω S : Set V} {B : Field} {p ψ : Scalar} {a o : V} {μ β : ℝ}
    (he : Equilibrium Ω B p) (flux : Flux Ω B p ψ)
    (compact : IsCompact S) (nonempty : S.Nonempty) (inside : S⊆Ω)
    (level : ∀ x∈S, ∀ᶠ y in 𝓝 x, ψ y=ψ x → y∈S)
    (regular : ∀ x∈S, grad ψ x≠0) (an : a≠0)
    (tangent : ∀ x∈S, act (K a o) ψ x=0) (comm : ∀ x∈S, variation (K a o) B x=0)
    (mer : ∀ x∈S, B x ⬝ᵥ K a o x=0)
    (pressure : ∀ x∈S, grad (totalPressure p B) x=μ • grad ψ x)
    (fluxRatio : ∀ x∈S, B x ×₃ K a o x=β • grad ψ x) : False := by
  have off (x : V) (hx : x∈S) : K a o x≠0 := by
    apply rotation_nonzero_on_tangent_flux_leaf he flux (inside hx) an (regular x hx)
    · filter_upwards [level x hx] with y hy eq
      exact tangent y (hy eq)
    · exact sub_eq_zero.mp (comm x hx)
  have bn : β≠0 := by
    intro zero
    obtain ⟨x,hx⟩ := nonempty
    have van := fluxRatio x hx
    rw [zero,zero_smul] at van
    have gram := cross_dot_cross (B x) (K a o x) (B x) (K a o x)
    rw [van,zero_dotProduct,mer x hx,zero_mul,sub_zero] at gram
    exact (mul_ne_zero (dotProduct_self_eq_zero.not.mpr (he.nonzero _ (subset_closure (inside hx))))
      (dotProduct_self_eq_zero.not.mpr (off x hx))) gram.symm
  let l := Real.sqrt (a ⬝ᵥ a)
  have apos : 0<a ⬝ᵥ a := lt_of_le_of_ne (Finset.sum_nonneg fun i _=>mul_self_nonneg _)
    (Ne.symm (dotProduct_self_eq_zero.not.mpr an))
  have lp : 0<l := Real.sqrt_pos.mpr apos
  let n := l⁻¹ • a
  have unit : n ⬝ᵥ n=1 := by
    change (l⁻¹ • a) ⬝ᵥ (l⁻¹ • a)=1
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← Real.sq_sqrt apos.le]
    change l⁻¹*(l⁻¹*l^2)=1
    field_simp; ring
  have scaled (x : V) : K n o x=l⁻¹ • K a o x := by simp [n,K]
  apply no_compact_meridional_first_integral (c := fun _=>l*μ/(2*β)) he flux compact nonempty inside level regular unit
  · intro x hx
    rw [scaled,smul_ne_zero_iff]
    exact ⟨inv_ne_zero lp.ne',off x hx⟩
  · intro x hx
    rw [scaled,dotProduct_smul,mer x hx,smul_zero]
  · exact fun _ _=>contDiffAt_const
  · intro x _; simp [act]
  · intro x hx
    have eqn := (equilibrium_total_pressure_acceleration he (inside hx)).symm.trans (pressure x hx)
    rw [scaled,map_smul,fluxRatio x hx,smul_smul,smul_smul]
    have coeff : l*μ/(2*β)*l⁻¹*β=μ/2 := by field_simp; ring
    rw [coeff]
    funext i
    have p := congrFun eqn i
    change 2 * _=μ*_ at p
    change _=(μ/2)* _
    linarith

/-- On this particular branch the ratio is determined on the face by the two
tangent fields. Its first integral property is proved using only tangential
differentiation along that face. -/
def generatorRatio (a o : V) (u : Field) (x : V) := (u x ⬝ᵥ K a o x)/(u x ⬝ᵥ u x)

theorem meridional_generator_ratio {Ω S : Set V} {B u : Field} {p ψ : Scalar} {a o : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (inside : S⊆Ω) (level : ∀ x∈S, ∀ᶠ y in 𝓝 x, ψ y=ψ x → y∈S)
    (regular : ∀ x∈S, grad ψ x≠0) (an : a≠0)
    (tangent : ∀ x∈S, act (K a o) ψ x=0) (comm : ∀ x∈S, variation (K a o) B x=0)
    (C : ∀ x∈S, B x ⬝ᵥ u x=0) (I : ∀ x∈S, B x ⬝ᵥ K a o x=0) :
    let β := generatorRatio a o u
    ∀ x∈S, K a o x=β x • u x ∧ β x≠0 ∧ ContDiffAt ℝ ∞ β x ∧ act B β x=0 := by
  intro β
  have sk : ContDiff ℝ ∞ (K a o) := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have su (x : V) (hx : x∈S) := smoothAt_of_near hq.smoothU (subset_closure (inside hx))
  have un (x : V) (hx : x∈S) : u x≠0 := by
    intro z
    apply regular x hx
    rw [←hq.crossEq x (inside hx),z,map_zero]
  have bs (x : V) (hx : x∈S) : ContDiffAt ℝ ∞ β x :=
    ((dotCLM.contDiff.contDiffAt.comp x (su x hx)).clm_apply sk.contDiffAt).div
      ((dotCLM.contDiff.contDiffAt.comp x (su x hx)).clm_apply (su x hx)) (dotProduct_self_eq_zero.not.mpr (un x hx))
  have props (x : V) (hx : x∈S) : K a o x=β x • u x ∧ β x≠0 := by
    let b := B x
    let v := u x
    let k := K a o x
    have nn := dotProduct_self_eq_zero.not.mpr (un x hx)
    have rank : (b ×₃ v) ⬝ᵥ (b ×₃ v)≠0 := dotProduct_self_eq_zero.not.mpr
      (by change B x ×₃ u x≠0; rw [hq.crossEq x (inside hx)]; exact regular x hx)
    have align : k=β x • v := by
      apply sub_eq_zero.mp
      apply QSR.VacuumRank.separates rank
      · rw [dotProduct_sub,dotProduct_smul,dotProduct_comm (b ×₃ v) v,dot_cross_self,smul_zero,sub_zero,
          dotProduct_comm (b ×₃ v) k]
        change K a o x ⬝ᵥ (B x ×₃ u x)=0
        rw [hq.crossEq x (inside hx),eval_grad]
        exact tangent x hx
      · rw [dotProduct_sub,dotProduct_smul,I x hx,C x hx,smul_zero,sub_zero]
      · change v ⬝ᵥ (k-((v ⬝ᵥ k)/(v ⬝ᵥ v)) • v)=0
        rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ nn,sub_self]
    refine ⟨align,?_⟩
    intro zero
    rw [zero,zero_smul] at align
    exact (rotation_nonzero_on_tangent_flux_leaf he hq.flux (inside hx) an (regular x hx)
      (by filter_upwards [level x hx] with y hy eq using tangent y (hy eq))
      (sub_eq_zero.mp (comm x hx))) align
  intro x hx
  refine ⟨(props x hx).1,(props x hx).2,bs x hx,?_⟩
  let G := fun y=>K a o y-β y • u y
  have db := (bs x hx).differentiableAt (by simp)
  have du := (su x hx).differentiableAt (by simp)
  have dk := sk.differentiable (by simp) x
  have dg : DifferentiableAt ℝ G x := dk.sub (db.smul du)
  have ps := smoothAt_of_near hq.flux.smoothFlux (subset_closure (inside hx))
  have pn : fderiv ℝ ψ x≠0 := by intro z; apply regular x hx; funext i; simp [grad,z]
  have bt : fderiv ℝ ψ x (B x)=0 := (eval_grad _ _ _).symm.trans (hq.flux.fieldTangent _ (inside hx))
  have dG : fderiv ℝ G x (B x)=0 := by
    funext i
    let e : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have de := e.hasFDerivAt.comp x dg.hasFDerivAt
    have dir := derivative_on_level (f := e ∘ G) (ps.hasStrictFDerivAt (by simp)) pn de.differentiableAt
      (by filter_upwards [level x hx] with y hy eq; simp [G,(props y (hy eq)).1]) bt
    rw [de.fderiv] at dir
    exact dir
  have first := sub_eq_zero.mp (interior_identities ho he hq (inside hx)).2.1
  have second := sub_eq_zero.mp (comm x hx)
  rw [(props x hx).1,map_smul,first] at second
  unfold G at dG
  rw [fderiv_sub dk (db.smul du),fderiv_smul db du] at dG
  change fderiv ℝ (K a o) x (B x)-(β x • fderiv ℝ u x (B x)+fderiv ℝ β x (B x) • u x)=0 at dG
  rw [←second] at dG
  have vv : fderiv ℝ β x (B x) • u x=0 := by abel_nf at dG; simpa using dG
  exact (smul_eq_zero.mp vv).resolve_right (un x hx)

/-- Leaf six in terms of its actual first normal total-pressure coefficient.
There is no prescribed normal coefficient or flux relabeling for B × K.
The gradient of T is allowed to vanish on this leaf (μ=0). -/
theorem no_double_zero_isodynamic_interface {Ω S : Set V} {B u : Field} {p ψ : Scalar} {a o : V} {μ : ℝ}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (compact : IsCompact S) (nonempty : S.Nonempty) (inside : S⊆Ω)
    (level : ∀ x∈S, ∀ᶠ y in 𝓝 x, ψ y=ψ x → y∈S)
    (regular : ∀ x∈S, grad ψ x≠0) (an : a≠0)
    (tangent : ∀ x∈S, act (K a o) ψ x=0) (comm : ∀ x∈S, variation (K a o) B x=0)
    (C : ∀ x∈S, B x ⬝ᵥ u x=0) (I : ∀ x∈S, B x ⬝ᵥ K a o x=0)
    (firstJet : ∀ x∈S, grad (totalPressure p B) x=μ • grad ψ x) : False := by
  let β := generatorRatio a o u
  have prop := meridional_generator_ratio ho he hq inside level regular an tangent comm C I
  let l := Real.sqrt (a ⬝ᵥ a)
  have aa : 0<a ⬝ᵥ a := lt_of_le_of_ne (Finset.sum_nonneg fun i _=>mul_self_nonneg _)
    (Ne.symm (dotProduct_self_eq_zero.not.mpr an))
  have lp : 0<l := Real.sqrt_pos.mpr aa
  let n := l⁻¹ • a
  have unit : n ⬝ᵥ n=1 := by
    change (l⁻¹ • a) ⬝ᵥ (l⁻¹ • a)=1
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← Real.sq_sqrt aa.le]
    change l⁻¹*(l⁻¹*l^2)=1
    field_simp; ring
  have scale (x : V) : K n o x=l⁻¹ • K a o x := by simp [n,K]
  let c := fun y => (l*μ)/(2*β y)
  apply no_compact_meridional_first_integral (a := n) (o := o) (c := c) he hq.flux compact nonempty inside level regular unit
  · intro x hx
    have un : u x≠0 := by
      intro z; apply regular x hx; rw [←hq.crossEq x (inside hx),z,map_zero]
    rw [scale,(prop x hx).1]
    exact smul_ne_zero (inv_ne_zero lp.ne') (smul_ne_zero (prop x hx).2.1 un)
  · intro x hx
    rw [scale,dotProduct_smul,I x hx,smul_zero]
  · intro x hx
    exact contDiffAt_const.div (contDiffAt_const.mul (prop x hx).2.2.1) (mul_ne_zero (by norm_num) (prop x hx).2.1)
  · intro x hx
    have ds : DifferentiableAt ℝ β x := (prop x hx).2.2.1.differentiableAt (by simp)
    have nz : 2*β x≠0 := mul_ne_zero (by norm_num) (prop x hx).2.1
    have db : fderiv ℝ β x (B x)=0 := (prop x hx).2.2.2
    let γ := fun t : ℝ=>x+t • B x
    have zero : γ 0=x := by simp [γ]
    have ray : HasDerivAt γ (B x) 0 := by
      simpa [γ] using ((hasDerivAt_id (0:ℝ)).smul_const (B x)).const_add x
    have der := ((zero.symm ▸ ds).hasFDerivAt.comp_hasDerivAt 0 ray)
    rw [zero,db] at der
    have v := (hasDerivAt_const 0 (l*μ)).div (der.const_mul 2) (show 2*β (γ 0)≠0 by rwa [zero])
    have sc : ContDiffAt ℝ ∞ c x := contDiffAt_const.div (contDiffAt_const.mul (prop x hx).2.2.1) nz
    have dc := sc.differentiableAt (by simp)
    have e := ((zero.symm ▸ dc).hasFDerivAt.comp_hasDerivAt 0 ray).unique v
    simpa [zero,act] using e
  · intro x hx
    have e := (equilibrium_total_pressure_acceleration he (inside hx)).symm.trans (firstJet x hx)
    have nz : β x≠0 := (prop x hx).2.1
    rw [scale,(prop x hx).1,map_smul,map_smul,hq.crossEq x (inside hx),smul_smul,smul_smul]
    have coeff : c x*l⁻¹*β x=μ/2 := by dsimp [c]; field_simp; ring
    rw [coeff]
    funext i
    have p := congrFun e i
    change 2*_ = μ*_ at p
    change _=(μ/2)*_
    linarith

/-- The transverse direction differentiated by the magnetic flux parameter.
Its Euclidean length generally differs from one. -/
def fluxNormal (ψ : Scalar) (x : V) : V := (grad ψ x ⬝ᵥ grad ψ x)⁻¹ • grad ψ x

theorem regular_face_first_jet {ψ f : Scalar} {x : V} {c μ : ℝ}
    (ps : ContDiffAt ℝ ∞ ψ x) (regular : grad ψ x≠0) (df : DifferentiableAt ℝ f x)
    (face : ∀ᶠ y in 𝓝 x, ψ y=ψ x → f y=c) (normal : fderiv ℝ f x (fluxNormal ψ x)=μ) :
    grad f x=μ • grad ψ x := by
  have pn : fderiv ℝ ψ x≠0 := by intro zero; apply regular; funext i; simp [grad,zero]
  have nz := dotProduct_self_eq_zero.not.mpr regular
  have normOne : fderiv ℝ ψ x (fluxNormal ψ x)=1 := by
    rw [←eval_grad,fluxNormal,smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ nz]
  funext i
  let w := basisVec i - fderiv ℝ ψ x (basisVec i) • fluxNormal ψ x
  have tan : fderiv ℝ ψ x w=0 := by simp [w,normOne]
  have vanish := derivative_on_level (f:=fun y=>f y-c) (ps.hasStrictFDerivAt (by simp)) pn (df.sub_const c)
    (by filter_upwards [face] with y hy h using sub_eq_zero.mpr (hy h)) tan
  rw [fderiv_sub_const] at vanish
  change fderiv ℝ f x (basisVec i-fderiv ℝ ψ x (basisVec i) • fluxNormal ψ x)=0 at vanish
  rw [map_sub,map_smul,normal,smul_eq_mul] at vanish
  change fderiv ℝ f x (basisVec i)=μ*fderiv ℝ ψ x (basisVec i)
  linarith

/-- The sixth face is already excluded by the zeroth and first transverse
strength coefficient being constant. Its flux pressure comes from Revision 4.
No higher-order flatness and no rotation-flux relabeling appear as premises. -/
theorem no_double_zero_constant_strength_jets {Ω S : Set V} {B u : Field} {p ψ : Scalar} {a o : V}
    {ℓ H₀ H₁ : ℝ} (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (compact : IsCompact S) (nonempty : S.Nonempty) (inside : S⊆Ω)
    (level : ∀ x∈S, ∀ᶠ y in 𝓝 x, ψ y=ψ x → y∈S) (value : ∀ x∈S, ψ x=ℓ)
    (regular : ∀ x∈S, grad ψ x≠0) (an : a≠0)
    (tangent : ∀ x∈S, act (K a o) ψ x=0) (comm : ∀ x∈S, variation (K a o) B x=0)
    (C : ∀ x∈S, B x ⬝ᵥ u x=0) (I : ∀ x∈S, B x ⬝ᵥ K a o x=0)
    (strength₀ : ∀ x∈S, QSR.FluxTransport.strength B x=H₀)
    (strength₁ : ∀ x∈S, fderiv ℝ (QSR.FluxTransport.strength B) x (fluxNormal ψ x)=H₁) : False := by
  obtain ⟨P,pp⟩ := hq.flux.pressureProfile
  apply no_double_zero_isodynamic_interface (μ:=2*deriv P ℓ+H₁) ho he hq compact nonempty inside
    level regular an tangent comm C I
  intro x hx
  have ix := subset_closure (inside hx)
  have sb := (smoothAt_of_near he.smoothB ix).differentiableAt (by simp)
  have dh : DifferentiableAt ℝ (QSR.FluxTransport.strength B) x :=
    (dotCLM.differentiableAt.comp x sb).clm_apply sb
  have dp := (smoothAt_of_near he.smoothP ix).differentiableAt (by simp)
  have pn : fderiv ℝ ψ x≠0 := by intro zero; apply regular x hx; funext i; simp [grad,zero]
  have g := regular_face_first_jet (smoothAt_of_near hq.flux.smoothFlux ix) (regular x hx) dh
    (by filter_upwards [level x hx] with y hy eq using strength₀ y (hy eq)) (strength₁ x hx)
  have d := (regular_pressure_profile ho he hq.flux (inside hx) pp pn).2
  rw [value x hx] at d
  funext i
  have gi := congrFun g i
  change fderiv ℝ (QSR.FluxTransport.strength B) x (basisVec i)=H₁*fderiv ℝ ψ x (basisVec i) at gi
  change fderiv ℝ (fun y=>2*p y+QSR.FluxTransport.strength B y) x (basisVec i)=
    (2*deriv P ℓ+H₁)*fderiv ℝ ψ x (basisVec i)
  rw [fderiv_add (dp.const_mul 2) dh,fderiv_const_mul dp,d]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,gi]
  ring

#print axioms logarithmic_radial_derivative
#print axioms no_closed_meridional_acceleration
#print axioms physical_meridional_jets
#print axioms no_compact_meridional_first_integral
#print axioms equilibrium_total_pressure_acceleration
#print axioms no_meridional_flux_first_jets
#print axioms meridional_generator_ratio
#print axioms no_double_zero_isodynamic_interface
#print axioms regular_face_first_jet
#print axioms no_double_zero_constant_strength_jets
end QSR.TokamakMeridionalObstruction
