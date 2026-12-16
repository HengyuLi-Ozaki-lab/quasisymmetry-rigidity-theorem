import JointCases148
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
noncomputable def speedW1k (i : ℕ) : ℕ :=
  if 17 ≤ i ∧ i ≤ 22 then i-16 else if 23 ≤ i ∧ i ≤ 28 then i-22 else
  if i=34 then 7 else if i=35 then 7 else 0

noncomputable def strictW1k (n j d : ℕ) (m : ℕ) : Bool :=
  let a := cost63 wt68 m 36
  let b := cost63 speedW1k m 36
  Nat.ble a n && Nat.ble b j && Nat.ble (a + 4*b + 4*d + 1) (n + 4*j)

noncomputable def insideW1k (n j d : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r => strictW1k n j d m && r)

noncomputable def checkW1k (n j d : ℕ) (p : Pack.Data) : Bool :=
  p.ok && insideW1k (n+p.d) j d p.p

variable {F : Type} [Field F] {O : ValuationSubring F} {t η l : F}
    {σ : ℕ → F} {n j d m : ℕ} {p : Raw}

theorem gapW1k (st : Reduces O t 0) (se : Reduces O η 0) (_nl : l ≠ 0)
    (lt : t^4/l ∈ O) (le : η/l ∈ O) {i b : ℕ} (gap : 4*d < i + 4*b) :
    Reduces O (t^i * η^b / l^d) 0 := by
  by_cases hd : d ≤ b
  · have eq : t^i * η^b / l^d = (t^i * η^(b-d)) * (η/l)^d := by
      rw [div_pow,← mul_div_assoc, mul_assoc,← pow_add,Nat.sub_add_cancel hd]
    rw [eq]
    have z := ((st.pow i).mul (se.pow (b-d))).mul (Reduces.self (⟨_,O.pow_mem le d⟩ : O))
    rcases eq_or_ne i 0 with hi|hi
    · rwa [zero_pow (by omega : b-d ≠ 0),mul_zero,zero_mul] at z
    rwa [zero_pow hi,zero_mul,zero_mul] at z
  have eq : t^i * η^b / l^d =
      t^(i-4*(d-b)) * ((t^4/l)^(d-b) * (η/l)^b) := by
    rw [div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.sub_add_cancel (by omega : b ≤ d),
      ← mul_div_assoc,← mul_assoc,← pow_mul,← pow_add,Nat.sub_add_cancel (by omega : 4*(d-b) ≤ i)]
  rw [eq]
  have mem := O.toSubring.mul_mem (O.pow_mem lt (d-b)) (O.pow_mem le b)
  have z := (st.pow (i-4*(d-b))).mul (Reduces.self (⟨_,mem⟩ : O))
  rwa [zero_pow (by omega : i-4*(d-b) ≠ 0),zero_mul] at z

theorem low_monoW1k (st : Reduces O t 0) (se : Reduces O η 0) (nl : l ≠ 0)
    (lt : t^4/l ∈ O) (le : η/l ∈ O)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt68 i * η ^ speedW1k i * σ i ∈ O)
    (ok : strictW1k n j d m = true) :
    Reduces O (t^n * η^j / l^d * Pack.value σ m) 0 := by
  have prod : t^(cost63 wt68 m 36) * η^(cost63 speedW1k m 36) * Pack.value σ m ∈ O := by
    have a : ∏ i ∈ Finset.range 36, (t ^ wt68 i * η ^ speedW1k i * σ i)^digit m i ∈ O := by
      apply O.prod_mem
      intro i hi
      exact O.pow_mem (slots i (Finset.mem_range.mp hi)) _
    simp only [mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at a
    rw [cost_sumx,cost_sumx]
    exact a
  simp only [strictW1k,Bool.and_eq_true,Nat.ble_eq] at ok
  let a := cost63 wt68 m 36
  let b := cost63 speedW1k m 36
  obtain ⟨⟨ha,hb⟩,hc⟩ := ok
  have z := (gapW1k st se nl lt le (d := d) (i := n-a) (b := j-b)
    (by dsimp [a,b];omega)).mul (Reduces.self (⟨_,prod⟩ : O))
  rw [zero_mul] at z
  change Reduces O (t^(n-a) * η^(j-b) / l^d * (t^a * η^b * Pack.value σ m)) 0 at z
  rw [show t^(n-a) * η^(j-b) / l^d * (t^a * η^b * Pack.value σ m) =
      (t^(n-a)*t^a) * (η^(j-b)*η^b) / l^d * Pack.value σ m by ring,
    ← pow_add,← pow_add,Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at z
  exact z

theorem low_rawW1k (st : Reduces O t 0) (se : Reduces O η 0) (nl : l ≠ 0)
    (lt : t^4/l ∈ O) (le : η/l ∈ O)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt68 i * η ^ speedW1k i * σ i ∈ O)
    (ok : insideW1k n j d p = true) :
    Reduces O (t^n * η^j / l^d * p.meaning σ) 0 := by
  induction p with
  | nil =>
    change Reduces O (_ * 0) 0
    rw [mul_zero]
    exact Reduces.zero O
  | node m u p ih =>
    obtain ⟨v,q⟩ := Bool.and_eq_true_iff.mp ok
    have z : Reduces O (u:F) (u:ResidueField O) :=
      ⟨(u:O),map_intCast O.subtype u,map_intCast _ _⟩
    have out := (z.mul (low_monoW1k st se nl lt le slots v)).add (ih q)
    rw [Raw.mn,mul_add,mul_left_comm _ (u:F)]
    rwa [mul_zero,zero_add] at out

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem lowW1k (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {η l : K} (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (se : Reduces O η 0)
    (nl : l ≠ 0) (lt : (k h)⁻¹^4/l ∈ O) (le : η/l ∈ O)
    (slots : ∀ i : ℕ, i<36 → (k h)⁻¹ ^ wt68 i * η ^ speedW1k i * symbol55 h r i ∈ O)
    (n j d : ℕ) (t : Term55) (cert : checkW1k n j d (Pack.runCode t) = true) :
    Reduces O ((k h)⁻¹ ^ n * η^j / l^d * read55 h r t) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let p := Pack.runCode t
  obtain ⟨ok,v⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨ns,_,eq⟩ := runCode_spec h r t ok
  have num := low_rawW1k st se nl lt le slots v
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
  change Reduces O (((k h)⁻¹^(n+p.d) * η^j / l^d * (read55 h r t * (p.s:K) *
      (k h * realInclusion m.a)^p.d)) / ((p.s:K)*(realInclusion m.a)^p.d)) (0 / _) at out
  rw [zero_div,pow_add,mul_pow,show (k h)⁻¹^n * (k h)⁻¹^p.d * η^j / l^d *
      (read55 h r t * (p.s:K) * (k h ^ p.d * (realInclusion m.a)^p.d)) =
      ((k h)⁻¹^n * η^j / l^d * read55 h r t) * ((p.s:K)*(realInclusion m.a)^p.d) *
        ((k h)⁻¹^p.d * (k h)^p.d) by ring,
      ← mul_pow,inv_mul_cancel₀ kn,one_pow,mul_one,mul_div_cancel_right₀ _ (den.nonzero nz)] at out
  exact out

variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}
theorem slotsW1k (co : ConstantsIn O) 
    (g : LogW1e h O η) (hw : W h ∈ O) :
    ∀ i : ℕ, i < 36 → (k h)⁻¹ ^ wt68 i * η ^ speedW1k i * symbol55 h r i ∈ O := by
  have kjet (n : ℕ) : (k h)⁻¹ ^ 1 * η^n * δ^[n] (k h) ∈ O := by
    rw [pow_one]
    exact multW1i h g (seeds δ _ _ 0).1 (by
      change (k h)⁻¹ * k h ∈ O; rw [inv_mul_cancel₀ (show k h ≠ 0 from inc_ne (curvature_nonzero h))];exact O.one_mem) n
  have ia : (algebraMap ℂ K (m.a:ℂ))⁻¹ ∈ O := by
    rw [← map_inv₀]
    exact co _
  have ok {z : K} (u : algebraMap ℂ K (m.a:ℂ)*z ∈ O) : z ∈ O := by
    have ne := (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
    have t := O.toSubring.mul_mem ia u
    rwa [← mul_assoc,inv_mul_cancel₀ ne,one_mul] at t
  have j0 : (k h)⁻¹ ^ 0 * η^0 * j h ∈ O := by
    rw [pow_zero,pow_zero,one_mul,one_mul]
    apply ok; rwa [← shear h]
  have jjet (n : ℕ) : (k h)⁻¹ ^ 0 * η^(n+1) * δ^[n+1] (j h) ∈ O :=
    multW1i h g (t := (k h)⁻¹ ^ 0) (seeds δ _ _ 0).2 (by simpa only [pow_zero,mul_one] using j0) (n+1)
  have re (z : ℝ) : (k h)⁻¹ ^ 0 * η^0 * realInclusion z ∈ O := by
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact co _
  intro i hi
  interval_cases i
  · exact kjet 0
  · exact j0
  · exact re m.a
  · exact re m.b
  · exact re m.lam
  · exact re r.K₀
  · exact re (r.p₂ 0)
  · exact re (r.p₂ 1)
  · exact re (r.p₂ 2)
  · exact re (r.m₂ 0)
  · exact re (r.m₂ 1)
  · exact re (r.m₂ 2)
  · exact re (r.f₃ 0)
  · exact re (r.f₃ 1)
  · exact re (r.f₃ 2)
  · exact re (r.f₃ 3)
  · exact re r.n₂
  · exact kjet 1
  · exact kjet 2
  · exact kjet 3
  · exact kjet 4
  · exact kjet 5
  · exact kjet 6
  · exact jjet 0
  · exact jjet 1
  · exact jjet 2
  · exact jjet 3
  · exact jjet 4
  · exact jjet 5
  · exact re r.C₂
  · exact re (r.m₃ 0)
  · exact re (r.m₃ 1)
  · exact re (r.m₃ 2)
  · exact re (r.m₃ 3)
  · exact kjet 7
  · exact jjet 6




end QSR.Integration.Ord.AxisField.Lower
