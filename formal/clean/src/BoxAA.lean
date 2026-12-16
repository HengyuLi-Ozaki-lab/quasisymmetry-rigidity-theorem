import SmallAA
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LiftAA
open FaceZ


variable {s t : K} {σ : ℕ → K} {R : Subring K}

noncomputable def isLow (m a b n : ℕ) : Bool :=
  let i := count 2 n 62
  let j := count 1 n 62
  decide (i ≤ a ∧ j ≤ b ∧ (a-i)%2=0 ∧ (i+2 ≤ a ∨ j+m ≤ b))

noncomputable def allLow (m a b : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun i _ _ z => isLow m a b i && z)

noncomputable def check (m a b : ℕ) (p : PackT.Data) : Bool :=
  p.ok && allLow m (a+p.d) (b+p.d) p.p

structure Frame (R : Subring K) (s t : K) (σ : ℕ → K) : Prop where
  co : ∀ c : ℂ, algebraMap ℂ K c ∈ R
  sm : s^2∈R
  tm : t∈R
  unit : (s*t*basis σ)⁻¹∈R
  nz : s*t*basis σ ≠ 0
  bounds : ∀ i : ℕ, i < 62 → s ^ weight 2 i * t ^ weight 1 i * σ i ∈ R

theorem Frame.mono (g : Frame R s t σ) (n : ℕ) :
    s ^ count 2 n 62 * t ^ count 1 n 62 * PackT.value σ n ∈ R := by
  have f (j : ℕ) (hj : j ≤ 62) :
      s ^ count 2 n j * t ^ count 1 n j * (∏ i ∈ Finset.range j, σ i ^ digit n i) ∈ R := by
    induction j with
    | zero =>
      rw [Finset.range_zero,Finset.prod_empty]
      change s ^ (0:ℕ) * t ^ (0:ℕ) * 1 ∈ R
      rw [pow_zero,pow_zero,one_mul,mul_one]
      exact R.one_mem
    | succ j ih =>
      rw [Finset.prod_range_succ]
      change s ^ (count 2 n j + weight 2 j * digit n j) *
        t ^ (count 1 n j + weight 1 j * digit n j) * _ ∈ R
      have z := R.pow_mem (g.bounds j hj) (digit n j)
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul] at z
      rw [pow_add,pow_add]
      convert R.mul_mem (ih (Nat.le_of_succ_le hj)) z using 1
      ring
  exact f 62 le_rfl


theorem Frame.small (g : Frame R s t σ) (m n a b : ℕ) (c : ℤ)
    (u : isLow m a b n=true) : Divides R (t^m) (s^2) (s^a*t^b*((c:K)*PackT.value σ n)) := by
  unfold isLow at u
  simp only [decide_eq_true_eq] at u
  obtain ⟨la,lb,ev,sm⟩ := u
  have v := R.mul_mem (intCast_mem R c) (g.mono n)
  let i := (a-count 2 n 62)/2
  let j := b-count 1 n 62
  have e : a-count 2 n 62 = 2*i := by unfold i;omega
  have f : Divides R (t^m) (s^2) (s^(a-count 2 n 62)*t^(b-count 1 n 62)) := by
    rw [e,pow_mul]
    rcases sm with h|h
    · obtain ⟨l,eq⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i from by omega)
      rw [eq,pow_add,pow_one,mul_assoc]
      exact (Divides.right _ _ _).mul (mul_mem (R.pow_mem g.sm l) (R.pow_mem g.tm _))
    · obtain ⟨l,eq⟩ := Nat.exists_eq_add_of_le (show m ≤ b-count 1 n 62 from by omega)
      rw [eq,pow_add]
      exact ((Divides.left _ _ _).mul (R.pow_mem g.tm l)).smul (R.pow_mem g.sm i)
  convert f.mul v using 1
  calc
    _ = (s^(a-count 2 n 62)*s^count 2 n 62)*(t^(b-count 1 n 62)*t^count 1 n 62)*
          ((c:K)*PackT.value σ n) := by rw [←pow_add,←pow_add,Nat.sub_add_cancel la,Nat.sub_add_cancel lb]
    _ = _ := by ring

theorem Frame.raw (g : Frame R s t σ) (m a b : ℕ) (p : Raw)
    (u : allLow m a b p = true) : Divides R (t^m) (s^2) (s^a*t^b*p.meaning σ) := by
  induction p with
  | nil =>
    change Divides R _ _ (_*(0:K))
    rw [mul_zero]
    exact Divides.zero _ _ _
  | node n c p ih =>
    change (isLow m a b n && allLow m a b p) = true at u
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp u
    rw [Raw.mn,mul_add]
    exact (g.small m n a b c l).add (ih r)

theorem Frame.transfer (m : ℕ) (g : Frame R s t σ) {p : PackT.Data} {a b : ℕ} {v : K}
    (val : PackT.Correct σ v p) (u : check m a b p = true) : Divides R (t^m) (s^2) (s^a*t^b*v) := by
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨ns,_,eq⟩ := val ok
  have sn : (p.s:K)≠0 := Nat.cast_ne_zero.mpr ns
  have inv : (p.s:K)⁻¹∈R := by simpa only [map_inv₀,map_natCast] using g.co ((p.s:ℂ)⁻¹)
  have f := g.raw m (a+p.d) (b+p.d) p.p all
  rw [eq] at f
  have z := f.mul (R.mul_mem (R.pow_mem g.unit p.d) inv)
  have hs := left_ne_zero_of_mul (left_ne_zero_of_mul g.nz)
  have ht := right_ne_zero_of_mul (left_ne_zero_of_mul g.nz)
  have hi := right_ne_zero_of_mul g.nz
  convert z using 1
  rw [pow_add,pow_add,inv_pow,←mul_inv_rev]
  apply (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero sn (pow_ne_zero _ g.nz))).mpr
  rw [mul_pow,mul_pow]
  ring



end LiftAA
end QSR.Integration.Ord.AxisField.Lower
