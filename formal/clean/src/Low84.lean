import Mono84
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {R : ValuationSubring F} {t β μ σ : F}
    {v : ℕ → F} {L J P n : ℕ} {p : Raw}

theorem low_raw84 (st : Reduces R t 0) (nt : t ≠ 0)
    (sb : Reduces R β 0) (nb : β ≠ 0) (sg : Reduces R σ 0)
    (bounded : μ/(t^2*β) ∈ R) (slots : Cap84 R L J t β μ σ v)
    (ok : inside84 L J P n p = true) :
    Reduces R (t^n * β^2 * μ^J * σ^P * p.meaning v) 0 := by
  induction p with
  | nil =>
    change Reduces R (_ * 0) 0
    rw [mul_zero];exact Reduces.zero R
  | node m u p ih =>
    obtain ⟨yes,q⟩ := Bool.and_eq_true_iff.mp ok
    have z : Reduces R (u:F) (u:ResidueField R) :=
      ⟨(u:R),map_intCast R.subtype u,map_intCast _ _⟩
    have out := (z.mul (mono84 st nt sb nb sg bounded slots yes)).add (ih q)
    rw [Raw.mn,mul_add,mul_left_comm _ (u:F)]
    rwa [mul_zero,zero_add] at out

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ γ : K} {l j D : ℕ}

theorem low84 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (g : Speed83 h O η τ)
    (sg : Reduces O γ 0) (slots : Cap84 O l j (k h)⁻¹ (beta83 h) τ γ (symbol55 h r))
    (term : Term55) (cert : check84 l j D (Pack.runCode term) = true) :
    Reduces O ((k h)⁻¹ ^ 4 * beta83 h ^ 2 * τ^j * γ^D * read55 h r term) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let data := Pack.runCode term
  obtain ⟨ok,vv⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨np,_,eq⟩ := runCode_spec h r term ok
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nb : beta83 h ≠ 0 := div_ne_zero g.en (pow_ne_zero _ (inv_ne_zero kn))
  have rat : τ / ((k h)⁻¹^2*beta83 h) ∈ O := by
    rw [beta83,mul_div_cancel₀ _ (pow_ne_zero _ (inv_ne_zero kn))]
    exact g.rate
  have num := low_raw84 st (inv_ne_zero kn) g.bs nb sg rat slots vv
  rw [eq] at num
  have nat : Reduces O (data.s:K) (data.s:ResidueField O) := by
    simpa only [map_natCast] using co.specialize (data.s:ℂ)
  have a : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have den := nat.mul (a.pow data.d)
  have nz : (data.s:ResidueField O) * (putConstant co (m.a:ℂ))^data.d ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr np)
      (pow_ne_zero _ ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)))
  have out := num.div den nz
  change Reduces O (((k h)⁻¹^(4+data.d) * beta83 h^2 * τ^j * γ^D *
      (read55 h r term * (data.s:K) * (k h * realInclusion m.a)^data.d)) /
      ((data.s:K)*(realInclusion m.a)^data.d)) (0 / _) at out
  rw [zero_div,pow_add,mul_pow,show (k h)⁻¹^4 * (k h)⁻¹^data.d * beta83 h^2 * τ^j * γ^D *
      (read55 h r term * (data.s:K) * (k h ^ data.d * (realInclusion m.a)^data.d)) =
      ((k h)⁻¹^4 * beta83 h^2 * τ^j * γ^D * read55 h r term) *
        ((data.s:K)*(realInclusion m.a)^data.d) * ((k h)⁻¹^data.d * (k h)^data.d) by ring,
      ← mul_pow,inv_mul_cancel₀ kn,one_pow,mul_one,mul_div_cancel_right₀ _ (den.nonzero nz)] at out
  exact out

end QSR.Integration.Ord.AxisField.Lower
