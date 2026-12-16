import Assembly44

/-! Conjugation along the real arclength axis, first on the analytic
ring, then on its fraction field. No evaluation at poles is required. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1400000

noncomputable def conjugateR : R →+* R where
  toFun a := ⟨fun t => starRingEnd ℂ (a.val t),
    fun t => (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (analytic a t)⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero (starRingEnd ℂ))
  map_one' := Subtype.ext (funext fun _ => map_one (starRingEnd ℂ))
  map_add' a b := Subtype.ext (funext fun t => map_add (starRingEnd ℂ) (a.val t) (b.val t))
  map_mul' a b := Subtype.ext (funext fun t => map_mul (starRingEnd ℂ) (a.val t) (b.val t))

theorem conjugateR_twice (a : R) : conjugateR (conjugateR a) = a := by
  apply Subtype.ext
  funext t
  exact star_star (a.val t)

theorem conjugateR_D (a : R) : conjugateR (D a) = D (conjugateR a) := by
  apply Subtype.ext
  funext t
  exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (analytic a t).differentiableAt.hasDerivAt).deriv.symm

private theorem conjugate_embedding : Function.Injective (inc.toRingHom.comp conjugateR) :=
  inc_injective.comp (Function.LeftInverse.injective conjugateR_twice)

noncomputable def conjugateK : K →+* K := IsFractionRing.lift conjugate_embedding

theorem conjugateK_inc (a : R) : conjugateK (inc a) = inc (conjugateR a) :=
  IsFractionRing.lift_algebraMap conjugate_embedding a

theorem conjugateK_twice (x : K) : conjugateK (conjugateK x) = x := by
  obtain ⟨a,b,_,rfl⟩ := fractions x
  simp only [map_div₀,conjugateK_inc,conjugateR_twice]

theorem conjugateK_delta (x : K) : conjugateK (δ x) = δ (conjugateK x) := by
  obtain ⟨a,b,hb,rfl⟩ := fractions x
  have ne : conjugateR b ≠ 0 := by
    intro e
    exact hb (by rw [←conjugateR_twice b,e,map_zero])
  rw [δ_frac a b hb]
  simp only [map_div₀,map_pow,map_sub,map_mul,conjugateK_inc,conjugateR_D]
  exact (δ_frac _ _ ne).symm

theorem conjugateK_constant (c : ℂ) :
    conjugateK (algebraMap ℂ K c) = algebraMap ℂ K (starRingEnd ℂ c) := by
  rw [←inc.commutes,conjugateK_inc,←inc.commutes]
  rfl

theorem conjugateK_real {a : R} {g : ℝ → ℝ} (ha : ∀ t, a.val t = (g t : ℂ)) :
    conjugateK (inc a) = inc a := by
  rw [conjugateK_inc]
  apply congrArg inc
  apply Subtype.ext
  funext t
  change starRingEnd ℂ (a.val t) = a.val t
  rw [ha,Complex.conj_ofReal]

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (f : Fiber δ (inc (curvature h)) (inc (shear h)))

theorem conjugateK_layer (n : ℕ) (x : K) (hx : x ∈ L h n) :
    conjugateK x ∈ L h n := by
  have k : conjugateK (inc (curvature h)) = inc (curvature h) :=
    conjugateK_real (g:=Pivot.k m) (fun _ => rfl)
  have j : conjugateK (inc (shear h)) = inc (shear h) :=
    conjugateK_real (g:=S m) (fun _ => rfl)
  have fixed (i : ℕ) {y : K} (hy : conjugateK y = y) : conjugateK (δ^[i] y) = δ^[i] y := by
    induction i with
    | zero => exact hy
    | succ i ih => rw [Function.iterate_succ_apply',conjugateK_delta,ih]
  refine IntermediateField.adjoin_induction ℂ (p:=fun t _ => conjugateK t ∈ L h n)
    ?_ ?_ ?_ ?_ ?_ hx
  · rintro t ⟨i,hi,rfl|rfl⟩
    · rw [fixed i k]
      exact (pair_mem δ _ _ hi).1
    · rw [fixed i j]
      exact (pair_mem δ _ _ hi).2
  · intro c
    rw [conjugateK_constant]
    exact (L h n).algebraMap_mem _
  · intro x y _ _ a b
    rw [map_add]
    exact add_mem a b
  · intro x _ a
    rw [map_inv₀]
    exact inv_mem a
  · intro x y _ _ a b
    rw [map_mul]
    exact mul_mem a b

theorem measured_reality (mf : MeasuredFiber h f) :
    ∃ σ : K →+* K, (∀ x ∈ L h 1, σ x ∈ L h 1) ∧ σ f.N = f.N ∧ σ f.s = f.s ∧
      σ f.ell = δ f.s / f.N - f.s^2/f.N^2 - f.ell := by
  obtain ⟨p,q,ep,eq,hp,hq⟩ := mf.1
  have k : conjugateK (inc (curvature h)) = inc (curvature h) :=
    conjugateK_real (g:=Pivot.k m) (fun _ => rfl)
  have x : conjugateK f.x = f.x := by
    rw [Fiber.x,ep,map_div₀,map_mul,map_pow,k,conjugateK_real hp,map_ofNat]
  have y : conjugateK f.y = f.y := by rw [Fiber.y,eq,conjugateK_real hq]
  have n : conjugateK f.N = f.N := by rw [Fiber.N,map_add,map_pow,map_pow,x,y]
  have s : conjugateK f.s = f.s := by rw [Fiber.s,conjugateK_delta,n]
  have i : conjugateK (Fiber.ii K) = -Fiber.ii K := by
    rw [Fiber.ii,conjugateK_constant,Complex.conj_I,map_neg]
  have z : conjugateK f.z = f.N/f.z := by
    rw [←f.reflected,Fiber.z,map_add,map_mul,x,i,y,neg_mul,sub_eq_add_neg]
  have rate : conjugateK f.m = f.s/f.N - f.m := by
    rw [Fiber.m,map_div₀,conjugateK_delta,z]
    exact f.reflected_m
  refine ⟨conjugateK,conjugateK_layer h 1,n,s,?_⟩
  rw [Fiber.ell,conjugateK_delta,rate,f.reflected_ell,div_pow]
  rfl

end QSR.Integration.Ord.AxisField
