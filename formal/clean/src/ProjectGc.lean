import RowsZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 65000
attribute [local instance] czW1f

abbrev Wt := ℤ × ℤ
noncomputable def wt (q : Wt) (i : ℕ) : ℤ :=
  if i<41 then
    if i=1 then 1 else if 17 ≤ i ∧ i ≤ 22 then ↑(i-16)
    else if 23 ≤ i ∧ i ≤ 28 then ↑(i-21)
    else if i=34 then 7 else if i=35 then 8 else 0
  else if i=41 then 1 else if i<52 then q.1 + ↑(i-42) else q.2 + ↑(i-52)

noncomputable def count (q : Wt) (n : ℕ) : ℕ → ℤ :=
  @Nat.rec (fun _ => ℤ) 0 (fun i u => u + wt q i * (digit n i:ℤ))

noncomputable def under (q r : Wt) (a b : ℕ) (n : ℕ) : Bool :=
  let x := count q n 62
  let y := count r n 62
  decide (x ≤ (a:ℤ) ∧ y ≤ (b:ℤ) ∧ (x < (a:ℤ) ∨ (q ≠ r ∧ y < (b:ℤ))))

noncomputable def allSmall (q r : Wt) (a b : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun i _ _ z => under q r a b i && z)

noncomputable def test (q r : Wt) (a b : ℕ) (p : PackT.Data) : Bool :=
  p.ok && allSmall q r a b p.p

structure Frame (O : ValuationSubring K) (s t : K) (q r : Wt) (σ : ℕ → K) : Prop where
  co : ConstantsIn O
  sm : Reduces O s 0
  tm : Reduces O t 0 ∨ (q=r ∧ t=1)
  ns : s≠0
  nt : t≠0
  nz : basis σ≠0
  unit : (basis σ)⁻¹∈O
  bounds : ∀ i : ℕ, i<62 → s ^ wt q i * t ^ wt r i * σ i ∈ O

variable {O : ValuationSubring K} {s t : K} {σ : ℕ → K} {q r : Wt}

theorem Frame.mono (g : Frame O s t q r σ) (n : ℕ) :
    s ^ count q n 62 * t ^ count r n 62 * PackT.value σ n ∈ O := by
  have f (j : ℕ) (hj : j ≤ 62) :
      s^count q n j * t^count r n j * (∏ i ∈ Finset.range j, σ i ^ digit n i) ∈ O := by
    induction j with
    | zero =>
      rw [Finset.range_zero,Finset.prod_empty]
      change s ^ (0:ℤ) * t ^ (0:ℤ) * 1 ∈ O
      rw [zpow_zero,zpow_zero,one_mul,one_mul]
      exact O.one_mem
    | succ j ih =>
      rw [Finset.prod_range_succ]
      change s^(count q n j + wt q j * (digit n j:ℤ)) *
        t^(count r n j + wt r j * (digit n j:ℤ)) * _ ∈ O
      have a := O.pow_mem (g.bounds j hj) (digit n j)
      rw [mul_pow,mul_pow,←zpow_natCast,←zpow_mul,←zpow_natCast,←zpow_mul] at a
      rw [zpow_add₀ g.ns,zpow_add₀ g.nt]
      convert O.toSubring.mul_mem (ih (Nat.le_of_succ_le hj)) a using 1
      ring
  exact f 62 le_rfl

theorem Frame.small (g : Frame O s t q r σ) (n a b : ℕ) (c : ℤ)
    (u : under q r a b n=true) : Reduces O (s^a*t^b*((c:K)*PackT.value σ n)) 0 := by
  unfold under at u
  simp only [decide_eq_true_eq] at u
  obtain ⟨la,lb,sm⟩ := u
  have v := O.toSubring.mul_mem (intCast_mem O.toSubring c) (g.mono n)
  let A := ((a:ℤ)-count q n 62).toNat
  let B := ((b:ℤ)-count r n 62).toNat
  have aa : (A:ℤ) + count q n 62 = (a:ℤ) := by unfold A;omega
  have bb : (B:ℤ) + count r n 62 = (b:ℤ) := by unfold B;omega
  have f : Reduces O (s^A*t^B) 0 := by
    rcases sm with h|⟨neq,h⟩
    · have sa := g.sm.pow A
      rw [zero_pow (show A≠0 by omega)] at sa
      have it : t∈O := g.tm.elim as_member (fun p => by rw [p.2];exact O.one_mem)
      exact smulW1f sa (O.pow_mem it B)
    · have st := (g.sm.pow A).mul ((g.tm.resolve_right (fun p => neq p.1)).pow B)
      rwa [zero_pow (show B≠0 by omega),mul_zero] at st
  convert smulW1f f v using 1
  calc
    _ = (s^A*s^count q n 62)*(t^B*t^count r n 62)*((c:K)*PackT.value σ n) := by
      rw [←zpow_natCast s A,←zpow_natCast t B,←zpow_add₀ g.ns,←zpow_add₀ g.nt,aa,bb,
        zpow_natCast,zpow_natCast]
    _ = _ := by ring

theorem Frame.raw (g : Frame O s t q r σ) (a b : ℕ) (p : Raw)
    (u : allSmall q r a b p = true) : Reduces O (s^a*t^b*p.meaning σ) 0 := by
  induction p with
  | nil =>
    change Reduces O (_*(0:K)) 0
    rw [mul_zero]
    exact Reduces.zero O
  | node n c p ih =>
    change (under q r a b n && allSmall q r a b p) = true at u
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp u
    rw [Raw.mn,mul_add]
    simpa only [zero_add] using (g.small n a b c l).add (ih r)

theorem Frame.transfer (g : Frame O s t q r σ) {p : PackT.Data} {a b : ℕ} {v : K}
    (val : PackT.Correct σ v p) (u : test q r a b p = true) : Reduces O (s^a*t^b*v) 0 := by
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨ns,_,eq⟩ := val ok
  have sn : (p.s:K)≠0 := Nat.cast_ne_zero.mpr ns
  have inv : (p.s:K)⁻¹∈O := by simpa only [map_inv₀,map_natCast] using g.co ((p.s:ℂ)⁻¹)
  have f := g.raw a b p.p all
  rw [eq] at f
  have z := smulW1f f (O.toSubring.mul_mem (O.pow_mem g.unit p.d) inv)
  convert z using 1
  rw [inv_pow,←mul_inv_rev]
  apply (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero sn (pow_ne_zero _ g.nz))).mpr
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m}

theorem read_head (f : Remaining) {p : PackT.Data} (g : Frame O s t q r (symbolW0q h f))
    (val : PackT.Correct (symbolW0q h f) 0 p) (a b : ℕ) (k : Term55)
    (chk : test q r a b ((runCode k).plus p.neg)=true) :
    Reduces O (s^a*t^b*readW0q h f k) 0 := by
  have c := (runCode_spec h f k).plus val.neg
  rw [neg_zero,add_zero] at c
  exact g.transfer c chk

end QSR.Integration.Ord.AxisField.Lower.ShearGc
