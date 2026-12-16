import FinalAE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTA
open FaceZ





variable {s t : K} {σ : ℕ → K} {q : Bool}

noncomputable def center (q : Bool) : ℕ := if q then 1 else 0
noncomputable def grad (q : Bool) : ℕ := if q then 0 else 1

noncomputable def degree (i : ℕ) : ℕ :=
  if i ≤ 1 then 1 else if 17 ≤ i ∧ i ≤ 22 then 1+(i-16) else
  if 23 ≤ i ∧ i ≤ 28 then 1+(i-22) else
  if i=34 ∨ i=35 then 1+7 else
  if i=41 then 1 else if 42 ≤ i ∧ i ≤ 51 then 1+(i-42) else
  if 52 ≤ i then 1+(i-52) else 0

noncomputable def tilt (q : Bool) (i : ℕ) : ℕ :=
  if i=0 then center q else if i=1 then grad q else
  if 17 ≤ i ∧ i ≤ 22 then center q + grad q*(i-16) else
  if 23 ≤ i ∧ i ≤ 28 then grad q + grad q*(i-22) else
  if i=34 then center q + grad q*7 else if i=35 then grad q + grad q*7 else
  if i=41 then grad q else if 42 ≤ i ∧ i ≤ 51 then grad q + grad q*(i-42) else
  if 52 ≤ i then 1 + grad q*(i-52) else 0

noncomputable def totalWeight (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ) 0 (fun i u => u + f i * digit n i)

noncomputable def under (q : Bool) (a b i : ℕ) : Bool :=
  let n := totalWeight degree i 62
  let j := totalWeight (tilt q) i 62
  decide (n < a ∧ j ≤ b)

noncomputable def allSmall (q : Bool) (a b : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun i _ _ z => under q a b i && z)

noncomputable def test (q : Bool) (a b : ℕ) (p : PackT.Data) : Bool := p.ok && allSmall q (a+p.d) (b+center q*p.d) p.p

structure Box (O : ValuationSubring K) (s t : K) (q : Bool) (σ : ℕ → K) : Prop where
  co : ConstantsIn O
  sm : Reduces O s 0
  tm : t ∈ O
  unit : (s*t^center q*basis σ)⁻¹∈O
  nz : s*t^center q*basis σ ≠ 0
  bounds : ∀ i : ℕ, i < 62 → s ^ degree i * t ^ tilt q i * σ i ∈ O

theorem Box.mono (g : Box O s t q σ) (n : ℕ) :
    s ^ totalWeight degree n 62 * t ^ totalWeight (tilt q) n 62 * PackT.value σ n ∈ O := by
  have f (j : ℕ) (hj : j ≤ 62) :
      s ^ totalWeight degree n j * t ^ totalWeight (tilt q) n j * (∏ i ∈ Finset.range j, σ i ^ digit n i) ∈ O := by
    induction j with
    | zero =>
      rw [Finset.range_zero,Finset.prod_empty]
      change s ^ (0:ℕ) * t ^ (0:ℕ) * 1 ∈ O
      rw [pow_zero,pow_zero,one_mul,mul_one]
      exact O.one_mem
    | succ j ih =>
      rw [Finset.prod_range_succ]
      change s ^ (totalWeight degree n j + degree j * digit n j) *
        t ^ (totalWeight (tilt q) n j + tilt q j * digit n j) * _ ∈ O
      have z := O.pow_mem (g.bounds j hj) (digit n j)
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul] at z
      rw [pow_add,pow_add]
      convert O.toSubring.mul_mem (ih (Nat.le_of_succ_le hj)) z using 1
      ring
  exact f 62 le_rfl

theorem Box.small (g : Box O s t q σ) (n a b : ℕ) (c : ℤ)
    (u : under q a b n=true) : Reduces O (s^a*t^b*((c:K)*PackT.value σ n)) 0 := by
  unfold under at u
  simp only [decide_eq_true_eq] at u
  obtain ⟨sm,lb⟩ := u
  have la := sm.le
  have v := O.toSubring.mul_mem (intCast_mem O.toSubring c) (g.mono n)
  have f : Reduces O (s^(a-totalWeight degree n 62)*t^(b-totalWeight (tilt q) n 62)) 0 := by
    have st := g.sm.pow (a-totalWeight degree n 62)
    rw [zero_pow (Nat.sub_pos_of_lt sm).ne'] at st
    exact smulW1f st (O.pow_mem g.tm (b-totalWeight (tilt q) n 62))
  convert smulW1f f v using 1
  calc
    _ = (s^(a-totalWeight degree n 62)*s^totalWeight degree n 62)*(t^(b-totalWeight (tilt q) n 62)*t^totalWeight (tilt q) n 62)*
          ((c:K)*PackT.value σ n) := by rw [←pow_add,←pow_add,Nat.sub_add_cancel la,Nat.sub_add_cancel lb]
    _ = _ := by ring

theorem Box.raw (g : Box O s t q σ) (a b : ℕ) (p : Raw)
    (u : allSmall q a b p = true) : Reduces O (s^a*t^b*p.meaning σ) 0 := by
  induction p with
  | nil =>
    change Reduces O (_*(0:K)) 0
    rw [mul_zero]
    exact Reduces.zero O
  | node n c p ih =>
    change (under q a b n && allSmall q a b p) = true at u
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp u
    rw [Raw.mn,mul_add]
    simpa only [zero_add] using (g.small n a b c l).add (ih r)

theorem Box.transfer (g : Box O s t q σ) {p : PackT.Data} {a b : ℕ} {v : K}
    (val : PackT.Correct σ v p) (u : test q a b p = true) : Reduces O (s^a*t^b*v) 0 := by
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨ns,_,eq⟩ := val ok
  have sn : (p.s:K)≠0 := Nat.cast_ne_zero.mpr ns
  have inv : (p.s:K)⁻¹∈O := by simpa only [map_inv₀,map_natCast] using g.co ((p.s:ℂ)⁻¹)
  have f := g.raw (a+p.d) (b+center q*p.d) p.p all
  rw [eq] at f
  have z := smulW1f f (O.toSubring.mul_mem (O.pow_mem g.unit p.d) inv)
  have hs := left_ne_zero_of_mul (left_ne_zero_of_mul g.nz)
  have ht := right_ne_zero_of_mul (left_ne_zero_of_mul g.nz)
  have hi := right_ne_zero_of_mul g.nz
  convert z using 1
  rw [pow_add,pow_add,pow_mul,inv_pow,←mul_inv_rev]
  apply (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero sn (pow_ne_zero _ g.nz))).mpr
  rw [mul_pow,mul_pow]
  ring



end CommonTA
end QSR.Integration.Ord.AxisField.Lower
