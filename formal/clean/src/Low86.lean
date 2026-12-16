import Mono86
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {R : ValuationSubring F} {t β μ γ : F}
    {v : ℕ → F} {J N b d : ℕ} {p : Raw}

theorem low_raw86 (st : Reduces R t 0) (nt : t ≠ 0) (sb : Reduces R β 0) (nb : β ≠ 0)
    (ns : γ ≠ 0) (ms : γ ∈ R) (sm : Reduces R (μ/(t^2*β)) 0)
    (bd : μ/(t^2*β)/γ ∈ R) (slots : Cap86 R t β μ γ v)
    (cap : p.cap b) (lim : 36*6*b<65536) (hj : J≤5)
    (ok : inside86 N J d p = true) :
    Reduces R (t^(2*N+d) * β^N * μ^J * p.meaning v / γ) 0 := by
  induction p with
  | nil =>
    change Reduces R (_ * 0 / γ) 0
    rw [mul_zero,zero_div]; exact Reduces.zero R
  | node m u p ih =>
    obtain ⟨yes,q⟩ := Bool.and_eq_true_iff.mp ok
    have z : Reduces R (u:F) (u:ResidueField R) :=
      ⟨(u:R),map_intCast R.subtype u,map_intCast _ _⟩
    have out := (z.mul (mono86 st nt sb nb ns ms sm bd slots cap.1 lim hj yes)).add (ih cap.2 q)
    rw [Raw.mn,mul_add,add_div,mul_left_comm _ (u:F),mul_div_assoc]
    rwa [mul_zero,zero_add] at out

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ σ : K} {n j : ℕ}

theorem low86 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (g : Speed83 h O η τ)
    (ns : σ ≠ 0) (ms : σ ∈ O) (sm : Reduces O (τ/eps83 h) 0) (bd : τ/eps83 h/σ ∈ O)
    (slots : Cap86 O (k h)⁻¹ (beta83 h) τ σ (symbol55 h r)) (hj : j≤5)
    (term : Term55) (cert : check86 n j (Pack.runCode term) = true) :
    Reduces O ((k h)⁻¹ ^ (2*n) * beta83 h ^ n * τ^j * read55 h r term / σ) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let data := Pack.runCode term
  simp only [check86,Bool.and_eq_true,Nat.ble_eq] at cert
  obtain ⟨⟨ok,lim⟩,vv⟩ := cert
  obtain ⟨np,cap,eq⟩ := runCode_spec h r term ok
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nb : beta83 h ≠ 0 := div_ne_zero g.en (pow_ne_zero _ (inv_ne_zero kn))
  have rat : (k h)⁻¹^2*beta83 h = eps83 h := mul_div_cancel₀ _ (pow_ne_zero _ (inv_ne_zero kn))
  rw [← rat] at sm bd
  have num := low_raw86 st (inv_ne_zero kn) g.bs nb ns ms sm bd slots cap lim hj vv
  rw [eq] at num
  have nat : Reduces O (data.s:K) (data.s:ResidueField O) := by
    simpa only [map_natCast] using co.specialize (data.s:ℂ)
  have a : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have den := nat.mul (a.pow data.d)
  have nz : (data.s:ResidueField O) * (putConstant co (m.a:ℂ))^data.d ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr np)
      (pow_ne_zero _ ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)))
  have out := num.div den nz
  change Reduces O (((k h)⁻¹^(2*n+data.d) * beta83 h^n * τ^j *
      (read55 h r term * (data.s:K) * (k h * realInclusion m.a)^data.d) / σ) /
      ((data.s:K)*(realInclusion m.a)^data.d)) (0 / _) at out
  rw [zero_div,pow_add,mul_pow,show (k h)⁻¹^(2*n) * (k h)⁻¹^data.d * beta83 h^n * τ^j *
      (read55 h r term * (data.s:K) * (k h ^ data.d * (realInclusion m.a)^data.d)) / σ =
      ((k h)⁻¹^(2*n) * beta83 h^n * τ^j * read55 h r term / σ) *
        ((data.s:K)*(realInclusion m.a)^data.d) * ((k h)⁻¹^data.d * (k h)^data.d) by ring,
      ← mul_pow,inv_mul_cancel₀ kn,one_pow,mul_one,mul_div_cancel_right₀ _ (den.nonzero nz)] at out
  exact out

theorem transfer86 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (g : Speed83 h O η τ)
    (ns : σ ≠ 0) (ms : σ ∈ O) (sm : Reduces O (τ/eps83 h) 0) (bd : τ/eps83 h/σ ∈ O)
    (slots : Cap86 O (k h)⁻¹ (beta83 h) τ σ (symbol55 h r)) (hj : j≤5)
    {row face : Term55} (zero : read55 h r row = 0)
    (cert : check86 n j (Pack.runCode (rem86 n row face)) = true) :
    Reduces O (beta83 h^n * τ^j * read55 h r face / σ) 0 := by
  have t := low86 h r co st g ns ms sm bd slots hj _ cert
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have re : read55 h r (rem86 n row face) = read55 h r (factor86 n)*read55 h r row -
      (k h)^(2*n)*read55 h r face := rfl
  rw [re,zero,mul_zero,zero_sub,mul_neg,neg_div] at t
  have v := t.neg
  rw [neg_neg,neg_zero,show (k h)⁻¹^(2*n)*beta83 h^n*τ^j*((k h)^(2*n)*read55 h r face) =
      ((k h)⁻¹*k h)^(2*n)*(beta83 h^n*τ^j*read55 h r face) by ring,
      inv_mul_cancel₀ nk,one_pow,one_mul] at v
  exact v

end QSR.Integration.Ord.AxisField.Lower
