import Gap74
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F} {t η s : F}
    {ph : Bool} {n d m : ℕ} {σ : ℕ → F} {p : Raw}

theorem raw74
    (slots : ∀ i : ℕ, i < 36 → t ^ wt68 i * η ^ speed70 i * σ i ∈ O)
    (gap : ∀ m, weight74 ph d m = true → ∀ z : F,
      t^(cost63 wt68 m 36) * η^(cost63 speed70 m 36) * z ∈ O →
        Reduces O (t^(n+d)*s*z) 0)
    (ok : inside74 ph d p = true) :
    Reduces O (t^(n+d) * s * p.meaning σ) 0 := by
  induction p with
  | nil =>
    change Reduces O (_ * 0) 0
    rw [mul_zero]
    exact Reduces.zero O
  | node m u p ih =>
    obtain ⟨v,q⟩ := Bool.and_eq_true_iff.mp ok
    have prod : t^(cost63 wt68 m 36)*η^(cost63 speed70 m 36)*Pack.value σ m ∈ O := by
      have u : ∏ i ∈ Finset.range 36, (t ^ wt68 i * η ^ speed70 i * σ i)^digit m i ∈ O := by
        apply O.prod_mem
        intro i hi
        exact O.pow_mem (slots i (Finset.mem_range.mp hi)) _
      simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at u
      rw [cost_sumx,cost_sumx]
      exact u
    have z : Reduces O (u:F) (u:ResidueField O) :=
      ⟨(u:O),map_intCast O.subtype u,map_intCast _ _⟩
    have out := (z.mul (gap _ v _ prod)).add (ih q)
    rw [Raw.mn,mul_add,mul_left_comm _ (u:F)]
    rwa [mul_zero,zero_add] at out

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem low74 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {η : K} (co : ConstantsIn O)
    (slots : ∀ i : ℕ, i<36 → (k h)⁻¹ ^ wt68 i * η ^ speed70 i * symbol55 h r i ∈ O)
    (n : ℕ) (s : K) (t : Term55) (cert : check74 ph (Pack.runCode t) = true)
    (gap : ∀ d m, weight74 ph d m = true → ∀ z : K,
      (k h)⁻¹^(cost63 wt68 m 36) * η^(cost63 speed70 m 36) * z ∈ O →
        Reduces O ((k h)⁻¹^(n+d)*s*z) 0) :
    Reduces O ((k h)⁻¹ ^ n * s * read55 h r t) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let p := Pack.runCode t
  obtain ⟨ok,v⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨ns,_,eq⟩ := runCode_spec h r t ok
  have num := raw74 slots (gap _) v
  rw [eq] at num
  have nat : Reduces O (p.s:K) (p.s:ResidueField O) := by
    simpa only [map_natCast] using co.specialize (p.s:ℂ)
  have a : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have den := nat.mul (a.pow p.d)
  have nz : (p.s:ResidueField O) * (putConstant co (m.a:ℂ))^p.d ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr ns)
      (pow_ne_zero _ ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)))
  have out := num.div den nz
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  change Reduces O (((k h)⁻¹^(n+p.d) * s * (read55 h r t * (p.s:K) *
      (k h * realInclusion m.a)^p.d)) / ((p.s:K)*(realInclusion m.a)^p.d)) (0 / _) at out
  rw [zero_div,pow_add,mul_pow,show (k h)⁻¹^n * (k h)⁻¹^p.d * s *
      (read55 h r t * (p.s:K) * (k h ^ p.d * (realInclusion m.a)^p.d)) =
      ((k h)⁻¹^n * s * read55 h r t) * ((p.s:K)*(realInclusion m.a)^p.d) *
        ((k h)⁻¹^p.d * (k h)^p.d) by ring,
      ← mul_pow,inv_mul_cancel₀ kn,one_pow,mul_one,mul_div_cancel_right₀ _ (den.nonzero nz)] at out
  exact out

end QSR.Integration.Ord.AxisField.Lower
