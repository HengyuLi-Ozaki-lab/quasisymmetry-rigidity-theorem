import Assembly104

/-! Non-strict two-weight test. Equality of both bounds certifies
membership only, allowing one power of the clock to be saved. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

noncomputable def cost106 (n j m : ℕ) : Bool :=
  let a := cost63 wt77 m 36
  let c := cost63 speed77 m 36
  Nat.ble c j && Nat.ble (a+2*c) (n+2*j)

noncomputable def inside106 (n j : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => cost106 n j m && r)

noncomputable def check106 (n j : ℕ) (p : Pack.Data) : Bool :=
  p.ok && inside106 (n+p.d) j p.p

variable {F : Type} [Field F] {O : ValuationSubring F} {t η : F}
    {σ : ℕ → F} {n j : ℕ} {p : Raw}

theorem mono106 {m : ℕ} (st : Reduces O t 0) (nt : t ≠ 0) (sm : Reduces O (η/t^2) 0)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt77 i * η ^ speed77 i * σ i ∈ O)
    (ok : cost106 n j m = true) : t^n * η^j * Pack.value σ m ∈ O := by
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
  change (Nat.ble b j && Nat.ble (a+2*b) (n+2*j)) = true at ok
  simp only [Bool.and_eq_true,Nat.ble_eq] at ok
  obtain ⟨hb,le⟩ := ok
  have pow : t^i*t^a = t^n*(t^2)^(j-b) := by
    rw [← pow_mul,← pow_add,← pow_add,show i+a = n+2*(j-b) by unfold i;omega]
  have factor : t^n * η^j * Pack.value σ m =
      (t^i * (η/t^2)^(j-b)) * (t^a * η^b * Pack.value σ m) := by
    rw [div_pow,show t^i * (η^(j-b)/(t^2)^(j-b)) * (t^a*η^b*Pack.value σ m) =
      ((t^i*t^a)/(t^2)^(j-b)) * (η^(j-b)*η^b) * Pack.value σ m by ring,
      pow,mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ nt)),← pow_add,Nat.sub_add_cancel hb]
  rw [factor]
  exact O.mul_mem _ _ (as_member ((st.pow i).mul (sm.pow (j-b)))) whole

theorem raw_bound106 (st : Reduces O t 0) (nt : t ≠ 0) (sm : Reduces O (η/t^2) 0)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt77 i * η ^ speed77 i * σ i ∈ O)
    (ok : inside106 n j p = true) :
    t^n * η^j * p.meaning σ ∈ O := by
  induction p with
  | nil =>
    change _ * (0:F) ∈ O
    rw [mul_zero]
    exact O.zero_mem
  | node m u p ih =>
    obtain ⟨v,q⟩ := Bool.and_eq_true_iff.mp ok
    rw [Raw.mn,mul_add,mul_left_comm _ (u:F)]
    exact O.add_mem _ _ (O.mul_mem _ _ (intCast_mem O.toSubring u)
      (mono106 st nt sm slots v)) (ih q)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem bound106 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {η : K} (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (slots : ∀ i : ℕ, i<36 → (k h)⁻¹ ^ wt77 i * η ^ speed77 i * symbol55 h r i ∈ O)
    (n j : ℕ) (t : Term55) (cert : check106 n j (Pack.runCode t) = true) :
    (k h)⁻¹ ^ n * η^j * read55 h r t ∈ O := by
  letI : CharZero (ResidueField O) := co.characteristic
  let p := Pack.runCode t
  obtain ⟨ok,v⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨ns,_,eq⟩ := runCode_spec h r t ok
  have num := raw_bound106 st (inv_ne_zero (inc_ne (curvature_nonzero h))) sm slots v
  rw [eq] at num
  have nat : Reduces O (p.s:K) (p.s:ResidueField O) := by
    simpa only [map_natCast] using co.specialize (p.s:ℂ)
  have a : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have den := nat.mul (a.pow p.d)
  have nz : (p.s:ResidueField O) * (putConstant co (m.a:ℂ))^p.d ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr ns)
      (pow_ne_zero _ ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)))
  have out := O.mul_mem _ _ num (as_member (den.inv nz))
  rw [← div_eq_mul_inv] at out
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  change (((k h)⁻¹^(n+p.d) * η^j * (read55 h r t * (p.s:K) *
      (k h * realInclusion m.a)^p.d)) / ((p.s:K)*(realInclusion m.a)^p.d)) ∈ O at out
  rw [pow_add,mul_pow,show (k h)⁻¹^n * (k h)⁻¹^p.d * η^j *
      (read55 h r t * (p.s:K) * (k h ^ p.d * (realInclusion m.a)^p.d)) =
      ((k h)⁻¹^n * η^j * read55 h r t) * ((p.s:K)*(realInclusion m.a)^p.d) *
        ((k h)⁻¹^p.d * (k h)^p.d) by ring,
      ← mul_pow,inv_mul_cancel₀ kn,one_pow,mul_one,mul_div_cancel_right₀ _ (den.nonzero nz)] at out
  exact out

end QSR.Integration.Ord.AxisField.Lower
