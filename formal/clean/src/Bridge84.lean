import Low84
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ γ : K} {l j D : ℕ}

theorem normalized84 (nx : X h ≠ 0) :
    hz83 h 0 = 1 ∧ (∀ i, beta83 h * hor81 h i = hz83 h i) ∧
      ∀ i, beta83 h * ver81 h i = vt83 h i := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have na : realInclusion m.a ≠ 0 :=
    (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  refine ⟨?_,fun i => ?_,fun i => ?_⟩
  · change 2 * realInclusion m.a * eps83 h * (k h)⁻¹ * δ (k h) = 1
    rw [eps83, show 2 * realInclusion m.a * (2 * realInclusion m.a * X h)⁻¹ *
        (k h)⁻¹ * δ (k h) = (2 * realInclusion m.a * X h)⁻¹ *
        (2 * realInclusion m.a * X h) by unfold X;rw [div_eq_mul_inv];ring]
    exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) na) nx)
  · unfold beta83 hor81 hz83
    field_simp
    ring
  · unfold vt83 ver81
    rw [show realInclusion m.a * δ^[i+1] (Third.j h) = δ^[i+1] (W h) from scaled_rates68 h _]

theorem principal_zero84 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (s : Speed83 h O η τ) (sg : Reduces O γ 0)
    (slots : Cap84 O l j (k h)⁻¹ (beta83 h) τ γ (symbol55 h r))
    {term top : Term55} (zero : read55 h r term = 0)
    (cert : check84 l j D (runCode (.sub term (.mul (.pow (.atom 0) 4) top))) = true) :
    Reduces O (beta83 h ^ 2 * τ^j * γ^D * read55 h r top) 0 := by
  have val := low84 h r co st s sg slots _ cert
  change Reduces O ((k h)⁻¹ ^ 4 * beta83 h^2 * τ^j * γ^D *
    (read55 h r term - (k h)^4*read55 h r top)) 0 at val
  rw [zero,zero_sub,mul_neg] at val
  have out := val.neg
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rw [neg_neg,neg_zero,show (k h)⁻¹ ^ 4 * beta83 h^2 * τ^j * γ^D *
    ((k h)^4*read55 h r top) = ((k h)⁻¹*k h)^4 * (beta83 h^2 * τ^j * γ^D * read55 h r top)
      by ring,inv_mul_cancel₀ nk,one_pow,one_mul] at out
  exact out

theorem vanish_single84 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (nx : X h ≠ 0)
    (s : Speed83 h O η τ) (sg : Reduces O γ 0)
    (slots : Cap84 O l j (k h)⁻¹ (beta83 h) τ γ (symbol55 h r)) (lim : j≤5)
    {term : Term55} {side : Bool} (zero : read55 h r term = 0)
    (cert : check84 l j 1 (runCode (.sub term (principal84 j side))) = true) :
    Reduces O (γ * τ^j * (if side then hz83 h j else vt83 h j)) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨one,hr,vr⟩ := normalized84 h nx
  have val := principal_zero84 h r co st s sg slots zero cert
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have rh : read55 h r (xSlot81 j) = hor81 h j := by interval_cases j <;> rfl
  have rv : read55 h r (z77 j) = ver81 h j := by interval_cases j <;> rfl
  have r0 : beta83 h * hor81 h 0 = 1 := (hr 0).trans one
  cases side
  · change Reduces O (beta83 h^2 * τ^j * γ^1 * (2*(hor81 h 0 * -read55 h r (z77 j)))) 0 at val
    rw [rv,show beta83 h^2 * τ^j * γ^1 * (2*(hor81 h 0 * -ver81 h j)) =
      (γ * τ^j * (beta83 h * ver81 h j)) * (-2) * (beta83 h * hor81 h 0) by ring,
      r0,mul_one,vr] at val
    have q := val.div two.neg (by norm_num)
    rw [mul_div_cancel_right₀ _ (by norm_num),zero_div] at q
    exact q
  · change Reduces O (beta83 h^2 * τ^j * γ^1 * (2*(hor81 h 0 * read55 h r (xSlot81 j)))) 0 at val
    rw [rh,show beta83 h^2 * τ^j * γ^1 * (2*(hor81 h 0 * hor81 h j)) =
      (γ * τ^j * (beta83 h * hor81 h j)) * 2 * (beta83 h * hor81 h 0) by ring,
      r0,mul_one,hr] at val
    have q := val.div two (by norm_num)
    rw [mul_div_cancel_right₀ _ (by norm_num),zero_div] at q
    exact q

theorem vanish_square84 (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (nx : X h ≠ 0)
    (s : Speed83 h O η τ) (sg : Reduces O γ 0)
    (slots : Cap84 O 2 4 (k h)⁻¹ (beta83 h) τ γ (symbol55 h r))
    (zero : read55 h r G81 = 0)
    (cert : check84 2 4 2 (runCode (.sub G81 principalG84)) = true)
    (f : Reduces O (γ * τ^2 * hz83 h 2) 0)
    (q : γ * τ^2 * vt83 h 2 ∈ O) :
    Reduces O (γ * τ^2 * vt83 h 2) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨_,hr,vr⟩ := normalized84 h nx
  have val := principal_zero84 h r co st s sg slots zero cert
  change Reduces O (beta83 h^2 * τ^4 * γ^2 * (2*((hor81 h 2)^2 + (ver81 h 2)^2))) 0 at val
  rw [show beta83 h^2 * τ^4 * γ^2 * (2*((hor81 h 2)^2 + (ver81 h 2)^2)) =
    2 * ((γ*τ^2*(beta83 h * hor81 h 2))^2 + (γ*τ^2*(beta83 h * ver81 h 2))^2)
    by ring,hr,vr] at val
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  obtain ⟨v,hv⟩ := (show ∃ v, Reduces O (γ*τ^2*vt83 h 2) v from ⟨_,Reduces.self (⟨_,q⟩ : O)⟩)
  have z := (two.mul ((f.pow 2).add (hv.pow 2))).unique val
  have e : v=0 := by
    have u := (mul_eq_zero.mp z).resolve_left (by norm_num)
    norm_num at u
    exact u
  rwa [e] at hv

end QSR.Integration.Ord.AxisField.Lower
