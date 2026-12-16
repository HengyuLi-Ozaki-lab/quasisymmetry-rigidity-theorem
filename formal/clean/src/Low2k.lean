import JointCases150
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 95000000
set_option maxRecDepth 110000
attribute [local instance] czW1f


theorem mono2k {F : Type} [Field F] {O : ValuationSubring F} {t η : F}
    {σ : ℕ → F} {n d m : ℕ} (st : t∈O) (nt : t≠0) (le : η/t^2∈O)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt68 i * η ^ speed70 i * σ i ∈ O)
    (ok : strict70 (2*d+1+n) d d m = true) :
    t^n * η^d * Pack.value σ m ∈ O := by
  have prod : t^(cost63 wt68 m 36) * η^(cost63 speed70 m 36) * Pack.value σ m ∈ O := by
    have a : ∏ i ∈ Finset.range 36, (t ^ wt68 i * η ^ speed70 i * σ i)^digit m i ∈ O := by
      apply O.prod_mem
      intro i hi
      exact O.pow_mem (slots i (Finset.mem_range.mp hi)) _
    simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at a
    rw [cost_sumx,cost_sumx]
    exact a
  simp only [strict70,Bool.and_eq_true,Nat.ble_eq] at ok
  let a := cost63 wt68 m 36
  let b := cost63 speed70 m 36
  obtain ⟨⟨ha,hb⟩,hc⟩ := ok

  have l : a≤2*(d-b)+n := by dsimp [a,b]; omega
  have eq : t^n * η^d * Pack.value σ m =
      (η/t^2)^(d-b)*t^(2*(d-b)+n-a)*(t^a*η^b*Pack.value σ m) := by
    rw [show (η/t^2)^(d-b)*t^(2*(d-b)+n-a)*(t^a*η^b*Pack.value σ m) =
        (η/t^2)^(d-b)*(t^(2*(d-b)+n-a)*t^a)*η^b*Pack.value σ m by ring,
        ← pow_add,Nat.sub_add_cancel l,pow_add,pow_mul,div_pow,
        ←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ nt))]
    rw [show η^(d-b)*t^n*η^b = t^n*(η^(d-b)*η^b) by ring,←pow_add,
        Nat.sub_add_cancel (show b≤d from hb)]
  rw [eq]
  exact O.toSubring.mul_mem (O.toSubring.mul_mem (O.pow_mem le _) (O.pow_mem st _)) prod

theorem raw2k {F : Type} [Field F] {O : ValuationSubring F} {t η : F}
    {σ : ℕ → F} {n d : ℕ} {p : Raw} (st : t∈O) (nt : t≠0) (le : η/t^2∈O)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt68 i * η ^ speed70 i * σ i ∈ O)
    (ok : inside70 (2*d+1+n) d d p = true) :
    t^n * η^d * p.meaning σ ∈ O := by
  induction p with
  | nil =>
    change _ * (0:F) ∈ O
    rw [mul_zero]
    exact O.zero_mem
  | node m u p ih =>
    obtain ⟨v,q⟩ := Bool.and_eq_true_iff.mp ok
    rw [Raw.mn,mul_add,mul_left_comm _ (u:F)]
    exact O.toSubring.add_mem (O.toSubring.mul_mem (intCast_mem _ u) (mono2k st nt le slots v)) (ih q)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem low2k (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : W h∈O) (hu : U h∈O) (ht : η*k h^2∈O)
    (d : ℕ) (t : Term55) (cert : check70 (2*d+1) d d (Pack.runCode t) = true) :
    η^d * read55 h r t ∈ O := by
  letI : CharZero (ResidueField O) := co.characteristic
  let p := Pack.runCode t
  obtain ⟨ok,v⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨ns,_,eq⟩ := runCode_spec h r t ok
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have le : η/(k h)⁻¹^2 ∈ O := by rw [inv_pow,div_inv_eq_mul];exact ht
  have num := raw2k (as_member st) (inv_ne_zero kn) le (slots70 h r co st g hw hu) v
  rw [eq] at num
  have nat : Reduces O (p.s:K) (p.s:ResidueField O) := by
    simpa only [map_natCast] using co.specialize (p.s:ℂ)
  have a : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have den := nat.mul (a.pow p.d)
  have nz : (p.s:ResidueField O) * (putConstant co (m.a:ℂ))^p.d ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr ns)
      (pow_ne_zero _ ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)))

  have out := as_member ((Reduces.self (⟨_,num⟩ : O)).div den nz)
  change ((k h)⁻¹^p.d * η^d * (read55 h r t * (p.s:K) *
      (k h * realInclusion m.a)^p.d)) / ((p.s:K)*(realInclusion m.a)^p.d) ∈ O at out
  rw [mul_pow,show (k h)⁻¹^p.d * η^d *
      (read55 h r t * (p.s:K) * (k h ^ p.d * (realInclusion m.a)^p.d)) =
      (η^d * read55 h r t) * ((p.s:K)*(realInclusion m.a)^p.d) * ((k h)⁻¹^p.d * (k h)^p.d) by ring,
      ← mul_pow,inv_mul_cancel₀ kn,one_pow,mul_one,mul_div_cancel_right₀ _ (den.nonzero nz)] at out
  exact out

end QSR.Integration.Ord.AxisField.Lower
