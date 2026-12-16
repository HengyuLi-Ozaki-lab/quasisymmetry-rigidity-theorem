import Weigh89
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {R : ValuationSubring F} {t β : F}
    {v : ℕ → F} {J b d : ℕ} {p : Raw}

theorem low_raw89 (st : Reduces R t 0) (sb : Reduces R β 0)
    (slots : Cap89 R t β v) (cap : p.cap b) (lim : 36*6*b<65536)
    (ok : inside89 J d p = true) :
    Reduces R ((t^2*β)^J * t^d * p.meaning v) 0 := by
  induction p with
  | nil =>
    change Reduces R (_ * 0) 0
    rw [mul_zero];exact Reduces.zero R
  | node m u p ih =>
    obtain ⟨yes,q⟩ := Bool.and_eq_true_iff.mp ok
    have z : Reduces R (u:F) (u:ResidueField R) :=
      ⟨(u:R),map_intCast R.subtype u,map_intCast _ _⟩
    have out := (z.mul (mono89 st sb slots cap.1 lim yes)).add (ih cap.2 q)
    rw [Raw.mn,mul_add,mul_left_comm _ (u:F)]
    rwa [mul_zero,zero_add] at out

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ γ : K}

theorem cap89 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : W h ∈ O) (hu : U h ∈ O)
    (sy : Reduces O (vt83 h 0) 0) (bd : ∀ i, i≤6 → PairBound84 h O (eps83 h) i) :
    Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r) := by
  have six : PairMem84 h O (eps83 h) 1 6 := by
    simp only [PairMem84,one_mul];exact bd 6 le_rfl
  have sl := cap88 h r co st g hw hu (fun i hi => bd i (by omega)) sy six
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have rat : (k h)⁻¹^2*beta83 h = eps83 h := mul_div_cancel₀ _ (pow_ne_zero _ (inv_ne_zero kn))
  intro i hi
  rw [rat]
  by_cases f : i=23
  · subst i
    have q := slots70 h r co st g hw hu 23 (by decide)
    change (k h)⁻¹^0 * η^0 * δ^[1] (Third.j h) ∈ O at q
    change (k h)⁻¹^0 * beta83 h ^ 0 * eps83 h ^ 0 * δ^[1] (Third.j h) ∈ O
    simpa only [pow_zero,one_mul] using q
  have q := (sl i hi (by have := cap_speed85 i hi;omega)).1
  simpa only [exp86,if_neg f,one_pow,mul_one] using q

theorem low89 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (sb : Reduces O (beta83 h) 0) (slots : Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r))
    (term : Term55) (cert : check89 J (Pack.runCode term) = true) :
    Reduces O (eps83 h ^ J * read55 h r term) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let data := Pack.runCode term
  simp only [check89,Bool.and_eq_true,Nat.ble_eq] at cert
  obtain ⟨⟨ok,lim⟩,vv⟩ := cert
  obtain ⟨np,cap,eq⟩ := runCode_spec h r term ok
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have rat : (k h)⁻¹^2*beta83 h = eps83 h := mul_div_cancel₀ _ (pow_ne_zero _ (inv_ne_zero kn))
  have num := low_raw89 st sb slots cap lim vv
  rw [eq,rat] at num
  have nat : Reduces O (data.s:K) (data.s:ResidueField O) := by
    simpa only [map_natCast] using co.specialize (data.s:ℂ)
  have a : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have den := nat.mul (a.pow data.d)
  have nz : (data.s:ResidueField O) * (putConstant co (m.a:ℂ))^data.d ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr np)
      (pow_ne_zero _ ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)))
  have out := num.div den nz
  change Reduces O ((eps83 h^J * (k h)⁻¹^data.d *
      (read55 h r term * (data.s:K) * (k h * realInclusion m.a)^data.d)) /
      ((data.s:K)*(realInclusion m.a)^data.d)) (0 / _) at out
  rw [zero_div,mul_pow,show eps83 h^J * (k h)⁻¹^data.d *
      (read55 h r term * (data.s:K) * (k h ^ data.d * (realInclusion m.a)^data.d)) =
      (eps83 h^J * read55 h r term) * ((data.s:K)*(realInclusion m.a)^data.d) *
        ((k h)⁻¹^data.d * (k h)^data.d) by ring,
      ← mul_pow,inv_mul_cancel₀ kn,one_pow,mul_one,mul_div_cancel_right₀ _ (den.nonzero nz)] at out
  exact out

theorem transfer89 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (sb : Reduces O (beta83 h) 0) (slots : Cap89 O (k h)⁻¹ (beta83 h) (symbol55 h r))
    {row face : Term55} {j fac : ℕ} (zero : read55 h r row = 0)
    (cert : check89 J (runCode (rem89 j fac row face)) = true) :
    Reduces O (eps83 h ^ J * read55 h r face) 0 := by
  have q := low89 h r co st sb slots _ cert
  change Reduces O (eps83 h ^ J * (((fac:K) * (realInclusion m.a)^j) * read55 h r row - read55 h r face)) 0 at q
  rw [zero,mul_zero,zero_sub,mul_neg] at q
  simpa only [neg_neg,neg_zero] using q.neg

end QSR.Integration.Ord.AxisField.Lower
