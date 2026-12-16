import Assembly64
/-! Strict curvature-weight truncation. Clear the power of k in the packed
denominator at the same time as the numerator, leaving only a unit. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000

noncomputable def wt68 (i : ℕ) : ℕ :=
  if i = 0 ∨ (17 ≤ i ∧ i ≤ 22) ∨ i = 34 then 1 else 0

noncomputable def inside68 (n : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r =>
    Nat.ble (cost63 wt68 m 36 + 1) n && r)

noncomputable def check68 (n : ℕ) (p : Pack.Data) : Bool :=
  p.ok && inside68 (n+p.d) p.p

variable {F : Type} [Field F] {O : ValuationSubring F} {ε : F}
  {σ : ℕ → F} {n m : ℕ} {p : Raw}

theorem low_mono68 (small : Reduces O ε 0)
    (slots : ∀ i : ℕ, i < 36 → ε ^ wt68 i * σ i ∈ O)
    (lt : cost63 wt68 m 36 + 1 ≤ n) :
    Reduces O (ε^n * Pack.value σ m) 0 := by
  have prod : ε^(cost63 wt68 m 36) * Pack.value σ m ∈ O := by
    have a : ∏ i ∈ Finset.range 36, (ε ^ wt68 i * σ i)^digit m i ∈ O := by
      apply O.prod_mem
      intro i hi
      exact O.pow_mem (slots i (Finset.mem_range.mp hi)) _
    simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at a
    rw [cost_sumx]
    exact a
  let v : O := ⟨_,prod⟩
  have r := (small.pow (n-cost63 wt68 m 36)).mul (Reduces.self v)
  rw [zero_pow (by omega : n-cost63 wt68 m 36 ≠ 0),zero_mul] at r
  dsimp only [v] at r
  rwa [← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : cost63 wt68 m 36 ≤ n)] at r

theorem low_raw68 (small : Reduces O ε 0)
    (slots : ∀ i : ℕ, i < 36 → ε ^ wt68 i * σ i ∈ O) (ok : inside68 n p = true) :
    Reduces O (ε^n * p.meaning σ) 0 := by
  induction p with
  | nil =>
    change Reduces O (ε^n * 0) 0
    rw [mul_zero]
    exact Reduces.zero O
  | node m u p ih =>
    obtain ⟨v,q⟩ := Bool.and_eq_true_iff.mp ok
    have z : Reduces O (u:F) (u:ResidueField O) :=
      ⟨(u:O),map_intCast O.subtype u,map_intCast _ _⟩
    have out := (z.mul (low_mono68 small slots (Nat.ble_eq.mp v))).add (ih q)
    rw [Raw.mn,mul_add,mul_left_comm _ (u:F)]
    rwa [mul_zero,zero_add] at out

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem low68 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    (co : ConstantsIn O) (small : Reduces O (k h)⁻¹ 0)
    (slots : ∀ i : ℕ, i<36 → (k h)⁻¹ ^ wt68 i * symbol55 h r i ∈ O)
    (n : ℕ) (t : Term55) (cert : check68 n (Pack.runCode t) = true) :
    Reduces O ((k h)⁻¹ ^ n * read55 h r t) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let p := Pack.runCode t
  obtain ⟨ok,v⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨ns,_,eq⟩ := runCode_spec h r t ok
  have num := low_raw68 small slots v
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
  change Reduces O (((k h)⁻¹^(n+p.d) * (read55 h r t * (p.s:K) *
      (k h * realInclusion m.a)^p.d)) / ((p.s:K)*(realInclusion m.a)^p.d)) (0 / _) at out
  rw [zero_div,pow_add,mul_pow,show (k h)⁻¹^n * (k h)⁻¹^p.d *
      (read55 h r t * (p.s:K) * (k h ^ p.d * (realInclusion m.a)^p.d)) =
      ((k h)⁻¹^n * read55 h r t) * ((p.s:K)*(realInclusion m.a)^p.d) *
        ((k h)⁻¹^p.d * (k h)^p.d) by ring,
      ← mul_pow,inv_mul_cancel₀ kn,one_pow,mul_one,mul_div_cancel_right₀ _ (den.nonzero nz)] at out
  exact out

end QSR.Integration.Ord.AxisField.Lower
