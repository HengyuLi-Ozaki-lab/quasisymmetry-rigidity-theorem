import Assembly131
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

noncomputable def wtjW0 (i : ℕ) : ℕ :=
  if i = 1 ∨ (23 ≤ i ∧ i ≤ 28) ∨ i = 35 then 1 else 0

noncomputable def costW0 (n j m : ℕ) : Bool :=
  Nat.ble (cost63 wt68 m 36) n && Nat.ble (cost63 wtjW0 m 36+1) j

noncomputable def insideW0 (n j : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => costW0 n j m && r)

noncomputable def checkW0 (n j : ℕ) (p : Pack.Data) : Bool :=
  p.ok && insideW0 (n+p.d) j p.p

noncomputable def remainderW0 : Term55 :=
  .sub (.mul (.lit 2) originalP59)
    (.mul (.mul (.pow (.atom 2) 3) (.pow (.atom 0) 4)) (.pow (.atom 1) 6))

set_option maxHeartbeats 300000000 in
theorem checkP_W0 : checkW0 4 6 (runCode remainderW0) = true := by
  decide +kernel

variable {F : Type} [Field F] {O : ValuationSubring F} {t η : F}
    {σ : ℕ → F} {n j : ℕ} {p : Raw}

theorem monoW0 {m : ℕ} (st : t ∈ O) (sm : Reduces O η 0)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt68 i * η ^ wtjW0 i * σ i ∈ O)
    (ok : costW0 n j m = true) : Reduces O (t^n * η^j * Pack.value σ m) 0 := by
  let a := cost63 wt68 m 36
  let b := cost63 wtjW0 m 36
  have whole : t^a * η^b * Pack.value σ m ∈ O := by
    have raw : ∏ k ∈ Finset.range 36,
        (t ^ wt68 k * η ^ wtjW0 k * σ k)^digit m k ∈ O := by
      apply O.prod_mem
      intro k hk
      exact O.pow_mem (slots k (Finset.mem_range.mp hk)) _
    simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at raw
    simp only [a,b,cost_sumx,Pack.value]
    exact raw
  change (Nat.ble a n && Nat.ble (b+1) j) = true at ok
  simp only [Bool.and_eq_true,Nat.ble_eq] at ok
  have out := ((Reduces.self (⟨t^(n-a),O.pow_mem st _⟩ : O)).mul
    (sm.pow (j-b))).mul (Reduces.self (⟨_,whole⟩ : O))
  have fact : t^(n-a)*η^(j-b)*(t^a*η^b*Pack.value σ m) =
      t^n*η^j*Pack.value σ m := by
    rw [← mul_assoc, mul_mul_mul_comm,← pow_add,← pow_add,Nat.sub_add_cancel ok.1,
      Nat.sub_add_cancel (by omega : b ≤ j)]
  rw [fact,zero_pow (by omega : j-b ≠ 0),mul_zero,zero_mul] at out
  exact out

theorem low_rawW0 (st : t ∈ O) (sm : Reduces O η 0)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt68 i * η ^ wtjW0 i * σ i ∈ O)
    (ok : insideW0 n j p = true) :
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
    have out := (z.mul (monoW0 st sm slots v)).add (ih q)
    rw [Raw.mn,mul_add,mul_left_comm _ (u:F)]
    rwa [mul_zero,zero_add] at out

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem lowW0 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {η : K} (co : ConstantsIn O) (st : (k h)⁻¹ ∈ O) (sm : Reduces O η 0)
    (slots : ∀ i : ℕ, i<36 → (k h)⁻¹ ^ wt68 i * η ^ wtjW0 i * symbol55 h r i ∈ O)
    (n j : ℕ) (t : Term55) (cert : checkW0 n j (Pack.runCode t) = true) :
    Reduces O ((k h)⁻¹ ^ n * η^j * read55 h r t) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let p := Pack.runCode t
  obtain ⟨ok,v⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨ns,_,eq⟩ := runCode_spec h r t ok
  have num := low_rawW0 st sm slots v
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
