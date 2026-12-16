import Cost81
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F} {t η : F}
    {σ : ℕ → F} {n j : ℕ} {p : Raw}

theorem mono81 {m : ℕ} (st : Reduces O t 0) (nt : t ≠ 0) (sm : Reduces O (η/t^2) 0)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt77 i * η ^ speed77 i * σ i ∈ O)
    (ok : cost81 n j m = true) : Reduces O (t^n * η^j * Pack.value σ m) 0 := by
  let a := cost63 wt77 m 36
  let b := cost63 speed77 m 36
  let i := n + 2*(j-b) - a
  have whole : t^a * η^b * Pack.value σ m ∈ O := by
    have raw : ∏ k ∈ Finset.range 36,
        (t ^ wt77 k * η ^ speed77 k * σ k)^digit m k ∈ O := by
      apply O.prod_mem
      intro k hk
      exact O.pow_mem (slots k (Finset.mem_range.mp hk)) _
    simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at raw
    simp only [a,b,cost_sumx,Pack.value]
    exact raw
  change (Nat.ble b j && Nat.ble (a+2*b) (n+2*j) &&
    (Nat.ble (b+1) j || Nat.ble (a+2*b+1) (n+2*j))) = true at ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at ok
  obtain ⟨⟨hb,le⟩,gap⟩ := ok
  have pow : t^i*t^a = t^n*(t^2)^(j-b) := by
    rw [← pow_mul,← pow_add,← pow_add,show i+a = n+2*(j-b) by unfold i;omega]
  have factor : t^n * η^j * Pack.value σ m =
      (t^i * (η/t^2)^(j-b)) * (t^a * η^b * Pack.value σ m) := by
    rw [div_pow,show t^i * (η^(j-b)/(t^2)^(j-b)) * (t^a*η^b*Pack.value σ m) =
      ((t^i*t^a)/(t^2)^(j-b)) * (η^(j-b)*η^b) * Pack.value σ m by ring,
      pow,mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ nt)),← pow_add,Nat.sub_add_cancel hb]
  rw [factor]
  have out := ((st.pow i).mul (sm.pow (j-b))).mul (Reduces.self (⟨_,whole⟩ : O))
  rcases gap with fast|strict
  · rw [zero_pow (by omega : j-b ≠ 0),mul_zero,zero_mul] at out
    exact out
  · rw [zero_pow (by unfold i; omega : i ≠ 0),zero_mul,zero_mul] at out
    exact out

theorem low_raw81 (st : Reduces O t 0) (nt : t ≠ 0) (sm : Reduces O (η/t^2) 0)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt77 i * η ^ speed77 i * σ i ∈ O)
    (ok : inside81 n j p = true) :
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
    have out := (z.mul (mono81 st nt sm slots v)).add (ih q)
    rw [Raw.mn,mul_add,mul_left_comm _ (u:F)]
    rwa [mul_zero,zero_add] at out

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem low81 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {η : K} (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (slots : ∀ i : ℕ, i<36 → (k h)⁻¹ ^ wt77 i * η ^ speed77 i * symbol55 h r i ∈ O)
    (n j : ℕ) (t : Term55) (cert : check81 n j (Pack.runCode t) = true) :
    Reduces O ((k h)⁻¹ ^ n * η^j * read55 h r t) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let p := Pack.runCode t
  obtain ⟨ok,v⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨ns,_,eq⟩ := runCode_spec h r t ok
  have num := low_raw81 st (inv_ne_zero (inc_ne (curvature_nonzero h))) sm slots v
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

theorem slots81 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {η : K} {w v b : ResidueField O} (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (hb : Reduces O ((X h)⁻¹/(k h)⁻¹^2) b) (nb : b ≠ 0) :
    ∀ i : ℕ, i<36 → (k h)⁻¹ ^ wt77 i * η ^ speed77 i * symbol55 h r i ∈ O := by
  intro i hi
  have sl := slots78 h r co st g hw hu (inv_mul_cancel₀ nx) i hi
  by_cases mark : mark77 i = true
  · have w₁ : wt68 i = 1 := by
      simp only [mark77,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at mark
      exact if_pos (.inr mark)
    rw [w₁,count78,if_pos mark,pow_one,pow_one] at sl
    rw [wt77,if_pos mark]
    have rat := as_member (hb.inv nb)
    rw [inv_div] at rat
    have valid := O.toSubring.mul_mem rat sl
    have eq : (k h)⁻¹^2/(X h)⁻¹ * ((k h)⁻¹*(X h)⁻¹*η^speed77 i*symbol55 h r i) =
        (k h)⁻¹^3 * η^speed77 i * symbol55 h r i := by
      rw [← mul_assoc,← mul_assoc,mul_left_comm _ (k h)⁻¹,div_mul_cancel₀ _ (inv_ne_zero nx)]
      ring
    rwa [eq] at valid
  · rw [count78,if_neg mark,pow_zero,mul_one] at sl
    rwa [wt77,if_neg mark]

end QSR.Integration.Ord.AxisField.Lower
