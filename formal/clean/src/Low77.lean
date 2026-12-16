import Mono77
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F} {t η : F}
    {σ : ℕ → F} {n j : ℕ} {p : Raw}

theorem low_raw77 (st : Reduces O t 0) (nt : t ≠ 0) (bd : η/t^2 ∈ O)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt77 i * η ^ speed77 i * σ i ∈ O ∧
      (mark77 i = true → Reduces O (t ^ wt77 i * η ^ speed77 i * σ i) 0))
    (ok : inside77 n j p = true) :
    Reduces O (t^n * η^j * p.meaning σ) 0 := by
  induction p with
  | nil =>
    change Reduces O (_ * 0) 0
    rw [mul_zero]
    exact Reduces.zero O
  | node m u p ih =>
    obtain ⟨v,q⟩ := Bool.and_eq_true_iff.mp ok
    have z : Reduces O (u:F) (u:ResidueField O) :=
      ⟨(u:O),map_intCast O.subtype u,map_intCast _ _⟩
    have out := (z.mul (mono77 st nt bd slots v)).add (ih q)
    rw [Raw.mn,mul_add,mul_left_comm _ (u:F)]
    rwa [mul_zero,zero_add] at out

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem low77 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {η : K} (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (bd : η/(k h)⁻¹^2 ∈ O)
    (slots : ∀ i : ℕ, i<36 → (k h)⁻¹ ^ wt77 i * η ^ speed77 i * symbol55 h r i ∈ O ∧
      (mark77 i = true → Reduces O ((k h)⁻¹ ^ wt77 i * η ^ speed77 i * symbol55 h r i) 0))
    (n j : ℕ) (t : Term55) (cert : check77 n j (Pack.runCode t) = true) :
    Reduces O ((k h)⁻¹ ^ n * η^j * read55 h r t) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let p := Pack.runCode t
  obtain ⟨ok,v⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨ns,_,eq⟩ := runCode_spec h r t ok
  have num := low_raw77 st (inv_ne_zero (inc_ne (curvature_nonzero h))) bd slots v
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
  change Reduces O (((k h)⁻¹^(n+p.d) * η^j * (read55 h r t * (p.s:K) *
      (k h * realInclusion m.a)^p.d)) / ((p.s:K)*(realInclusion m.a)^p.d)) (0 / _) at out
  rw [zero_div,pow_add,mul_pow,show (k h)⁻¹^n * (k h)⁻¹^p.d * η^j *
      (read55 h r t * (p.s:K) * (k h ^ p.d * (realInclusion m.a)^p.d)) =
      ((k h)⁻¹^n * η^j * read55 h r t) * ((p.s:K)*(realInclusion m.a)^p.d) *
        ((k h)⁻¹^p.d * (k h)^p.d) by ring,
      ← mul_pow,inv_mul_cancel₀ kn,one_pow,mul_one,mul_div_cancel_right₀ _ (den.nonzero nz)] at out
  exact out

end QSR.Integration.Ord.AxisField.Lower
