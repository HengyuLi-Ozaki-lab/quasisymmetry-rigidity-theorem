import RowsZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 160000000
set_option maxRecDepth 165000
attribute [local instance] czW1f

abbrev Weight := ℕ → ℤ

noncomputable def count (q : Weight) (n : ℕ) : ℕ → ℤ :=
  @Nat.rec (fun _ => ℤ) 0 (fun i u => u + q i * (digit n i:ℤ))

noncomputable def under (p q r : Weight) (a b c : ℤ) (n : ℕ) : Bool :=
  let x := count p n 62
  let y := count q n 62
  let z := count r n 62
  decide (x ≤ a ∧ y ≤ b ∧ z ≤ c ∧ (x < a ∨ y < b ∨ z < c))

noncomputable def allSmall (p q r : Weight) (a b c : ℤ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun i _ _ z => under p q r a b c i && z)

noncomputable def offset (p : Weight) (a : ℤ) (d : ℕ) := a+(p 0+p 2)*d

noncomputable def test (p q r : Weight) (a b c : ℤ) (m : PackT.Data) : Bool :=
  m.ok && allSmall p q r (offset p a m.d) (offset q b m.d) (offset r c m.d) m.p

structure Frame (O : ValuationSubring K) (s t u : K) (p q r : Weight) (σ : ℕ → K) : Prop where
  co : ConstantsIn O
  sm : Reduces O s 0
  tm : Reduces O t 0
  um : Reduces O u 0
  ns : s≠0
  nt : t≠0
  nu : u≠0
  nz : basis σ≠0
  unit : (s^(p 0+p 2)*t^(q 0+q 2)*u^(r 0+r 2)*basis σ)⁻¹∈O
  bounds : ∀ i : ℕ, i<62 → s ^ p i * t ^ q i * u ^ r i * σ i ∈ O

variable {O : ValuationSubring K} {s t u : K} {σ : ℕ → K} {p q r : Weight}

theorem Frame.mono (g : Frame O s t u p q r σ) (n : ℕ) :
    s ^ count p n 62 * t ^ count q n 62 * u ^ count r n 62 * PackT.value σ n ∈ O := by
  have f (j : ℕ) (hj : j ≤ 62) :
      s^count p n j * t^count q n j * u^count r n j *
        (∏ i ∈ Finset.range j, σ i ^ digit n i) ∈ O := by
    induction j with
    | zero =>
      rw [Finset.range_zero,Finset.prod_empty]
      change s ^ (0:ℤ) * t ^ (0:ℤ) * u ^ (0:ℤ) * 1 ∈ O
      rw [zpow_zero,zpow_zero,zpow_zero,one_mul,one_mul,mul_one]
      exact O.one_mem
    | succ j ih =>
      rw [Finset.prod_range_succ]
      change s ^ (count p n j + p j * digit n j) *
        t ^ (count q n j + q j * digit n j) * u ^ (count r n j + r j * digit n j) * _ ∈ O
      have a := O.pow_mem (g.bounds j hj) (digit n j)
      rw [mul_pow,mul_pow,mul_pow,←zpow_natCast,←zpow_natCast,←zpow_natCast,
        ←zpow_mul,←zpow_mul,←zpow_mul] at a
      rw [zpow_add₀ g.ns,zpow_add₀ g.nt,zpow_add₀ g.nu]
      convert O.toSubring.mul_mem (ih (Nat.le_of_succ_le hj)) a using 1
      ring
  exact f 62 le_rfl

theorem Frame.small (g : Frame O s t u p q r σ) (n : ℕ) (a b c d : ℤ)
    (h : under p q r a b c n=true) :
    Reduces O (s^a*t^b*u^c*((d:K)*PackT.value σ n)) 0 := by
  unfold under at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨la,lb,lc,sm⟩ := h
  have v := O.toSubring.mul_mem (intCast_mem O.toSubring d) (g.mono n)
  let A := (a-count p n 62).toNat
  let B := (b-count q n 62).toNat
  let C := (c-count r n 62).toNat
  have aa : (A:ℤ) + count p n 62 = a := by unfold A;omega
  have bb : (B:ℤ) + count q n 62 = b := by unfold B;omega
  have cc : (C:ℤ) + count r n 62 = c := by unfold C;omega
  have f : Reduces O (s^A*t^B*u^C) 0 := by
    have z := ((g.sm.pow A).mul (g.tm.pow B)).mul (g.um.pow C)
    rcases sm with h|h|h
    · rwa [zero_pow (show A≠0 by omega),zero_mul,zero_mul] at z
    · rwa [zero_pow (show B≠0 by omega),mul_zero,zero_mul] at z
    · rwa [zero_pow (show C≠0 by omega),mul_zero] at z
  convert smulW1f f v using 1
  calc
    _ = (s^A*s^count p n 62)*(t^B*t^count q n 62)*(u^C*u^count r n 62)*
       ((d:K)*PackT.value σ n) := by
      rw [←zpow_natCast s A,←zpow_natCast t B,←zpow_natCast u C,←zpow_add₀ g.ns,
        ←zpow_add₀ g.nt,←zpow_add₀ g.nu,aa,bb,cc]
    _ = _ := by ring

theorem Frame.raw (g : Frame O s t u p q r σ) (a b c : ℤ) (m : Raw)
    (h : allSmall p q r a b c m = true) : Reduces O (s^a*t^b*u^c*m.meaning σ) 0 := by
  induction m with
  | nil =>
    change Reduces O (_*(0:K)) 0
    rw [mul_zero]
    exact Reduces.zero O
  | node n d m ih =>
    change (under p q r a b c n && allSmall p q r a b c m) = true at h
    obtain ⟨l,z⟩ := Bool.and_eq_true_iff.mp h
    rw [Raw.mn,mul_add]
    simpa only [zero_add] using (g.small n a b c d l).add (ih z)

theorem Frame.transfer (g : Frame O s t u p q r σ) {m : PackT.Data} {a b c : ℤ} {v : K}
    (val : PackT.Correct σ v m) (h : test p q r a b c m = true) :
    Reduces O (s^a*t^b*u^c*v) 0 := by
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ns,_,eq⟩ := val ok
  have sn : (m.s:K)≠0 := Nat.cast_ne_zero.mpr ns
  have inv : (m.s:K)⁻¹∈O := by simpa only [map_inv₀,map_natCast] using g.co ((m.s:ℂ)⁻¹)
  have f := g.raw _ _ _ m.p all
  rw [eq] at f
  have z := smulW1f f (O.toSubring.mul_mem (O.pow_mem g.unit m.d) inv)
  convert z using 1
  have nz : s^(p 0+p 2)*t^(q 0+q 2)*u^(r 0+r 2)*basis σ≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ g.ns)
    (zpow_ne_zero _ g.nt)) (zpow_ne_zero _ g.nu)) g.nz
  unfold offset
  rw [inv_pow,←mul_inv_rev]
  apply (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero sn (pow_ne_zero _ nz))).mpr
  conv_rhs =>
    rw [zpow_add₀ g.ns,zpow_add₀ g.nt,zpow_add₀ g.nu,zpow_mul,zpow_mul,zpow_mul,
      zpow_natCast,zpow_natCast,zpow_natCast]
  rw [mul_pow,mul_pow,mul_pow]
  ring

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
