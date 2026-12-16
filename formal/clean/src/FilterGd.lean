import PullGd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGd
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}
variable {σ : ℕ → K} {q p : Wt} {a b : ℕ}

noncomputable def permit (q p : Wt) (a b n : ℕ) : Bool :=
  ShearGc.under q p a b n ||
    decide (count q n 62 = (a:ℤ) ∧ count p n 62 = (b:ℤ) ∧
      (0<digit n 42 ∨ 0<digit n 43 ∨ 0<digit n 44 ∨ 0<digit n 45 ∨ 0<digit n 46))

noncomputable def vanish (q p : Wt) (a b : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun n _ _ ok => permit q p a b n && ok)

noncomputable def low (q p : Wt) (a b : ℕ) (d : PackT.Data) : Bool :=
  d.ok && vanish q p a b d.p

def Quiet (O : ValuationSubring K) (s t : K) (q p : Wt) (σ : ℕ → K) : Prop :=
  ∀ j, 42≤j → j≤46 → Reduces O (s^wt q j * t^wt p j * σ j) 0

theorem quiet (r : Remaining) (f : Origin h O e i κ ι) (_g : Frame O s t q p (shifted h r i))
    (eq : e=s*t) (xq : q.1=1) (xp : p.1=1) : Quiet O s t q p (shifted h r i) := by
  intro j hj jl
  let n := j-42
  have hx := ((simple f.toLocal (xmem h) f.hx).run f.toLocal n).value
  rw [mul_zero] at hx
  have y : wt q j = 1+(n:ℤ) := by
    simp only [wt,if_neg (show ¬j<41 by omega),if_neg (show j≠41 by omega),
      if_pos (show j<52 by omega),xq]; rfl
  have z : wt p j = 1+(n:ℤ) := by
    simp only [wt,if_neg (show ¬j<41 by omega),if_neg (show j≠41 by omega),
      if_pos (show j<52 by omega),xp]; rfl
  have v : shifted h r i j=δ^[n] (X h) := by
    simp [shifted,symbolW0q,show j≠41 by omega,show ¬j<41 by omega,show ¬52≤j by omega,
      show j<52 by omega,n]
  rw [y,z,v,←mul_zpow,←eq,zpow_add₀ f.ne,zpow_one,zpow_natCast]
  exact hx

theorem weighted (g : Frame O s t q p σ) (n m : ℕ) :
    s^count q n m*t^count p n m*(∏ j ∈ Finset.range m, σ j^digit n j) =
      ∏ j ∈ Finset.range m, (s^wt q j * t^wt p j * σ j)^digit n j := by
  induction m with
  | zero =>
    change s^(0:ℤ)*t^(0:ℤ)*_=_
    rw [Finset.range_zero,Finset.prod_empty,Finset.prod_empty,zpow_zero,zpow_zero,one_mul,one_mul]
  | succ m ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,←ih]
    change s^(count q n m+wt q m*(digit n m:ℤ))*t^(count p n m+wt p m*(digit n m:ℤ))*_ = _
    rw [zpow_add₀ g.ns,zpow_add₀ g.nt,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,mul_pow (_ * _),
      mul_pow (s^wt q m)]
    ring

theorem tiny (g : Frame O s t q p σ) (u : Quiet O s t q p σ)
    (n : ℕ) (c : ℤ) (chk : permit q p a b n=true) :
    Reduces O (s^a*t^b*((c:K)*PackT.value σ n)) 0 := by
  rcases Bool.or_eq_true_iff.mp chk with h|h
  · exact g.small n a b c h
  obtain ⟨qa,pb,v⟩ := of_decide_eq_true h
  obtain ⟨j,lo,hi,d⟩ : ∃ j, 42≤j ∧ j≤46 ∧ 0<digit n j := by
    rcases v with v|v|v|v|v
    · exact ⟨42,by decide,by decide,v⟩
    · exact ⟨43,by decide,by decide,v⟩
    · exact ⟨44,by decide,by decide,v⟩
    · exact ⟨45,by decide,by decide,v⟩
    · exact ⟨46,by decide,by decide,v⟩
  let m (v : ℕ) := (s^wt q v * t^wt p v * σ v)^digit n v
  have z := (u j lo hi).pow (digit n j)
  rw [zero_pow d.ne'] at z
  have bnd : (∏ v ∈ (Finset.range 62).erase j, m v)∈O := by
    exact O.prod_mem (fun v hv => O.pow_mem (g.bounds v
      (Finset.mem_range.mp (Finset.mem_of_mem_erase hv))) _)
  have hit : Reduces O (∏ v ∈ Finset.range 62,m v) 0 := by
    rw [←Finset.mul_prod_erase _ m (Finset.mem_range.mpr (show j<62 by omega))]
    exact smulW1f z bnd
  have eq := weighted g n 62
  rw [qa,pb,zpow_natCast,zpow_natCast] at eq
  change s^a*t^b*PackT.value σ n=(∏ v ∈ Finset.range 62,m v) at eq
  rw [←eq] at hit
  convert smulW1f hit (intCast_mem O.toSubring c) using 1
  ring

theorem take_small (g : Frame O s t q p σ) (u : Quiet O s t q p σ)
    {d : PackT.Data} {v : K} (val : Correct σ v d) (chk : low q p a b d=true) :
    Reduces O (s^a*t^b*v) 0 := by
  obtain ⟨ok,yes⟩ := Bool.and_eq_true_iff.mp chk
  obtain ⟨ns,_,eq⟩ := val ok
  have sn : (d.s:K)≠0 := Nat.cast_ne_zero.mpr ns
  have inv : (d.s:K)⁻¹∈O := by simpa only [map_inv₀,map_natCast] using g.co ((d.s:ℂ)⁻¹)
  have go (p0 : Raw) (ok : vanish q p a b p0=true) : Reduces O (s^a*t^b*p0.meaning σ) 0 := by
    induction p0 with
    | nil =>
      change Reduces O (_*(0:K)) 0
      rw [mul_zero]
      exact Reduces.zero O
    | node n c p0 ih =>
      change (permit q p a b n && vanish q p a b p0) = true at ok
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
      rw [Raw.mn,mul_add]
      simpa only [zero_add] using (tiny g u n c l).add (ih r)
  have f := go d.p yes
  rw [eq] at f
  have z := smulW1f f (O.toSubring.mul_mem (O.pow_mem g.unit d.d) inv)
  convert z using 1
  rw [inv_pow,←mul_inv_rev]
  apply (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero sn (pow_ne_zero _ g.nz))).mpr
  ring

theorem translated (g : Frame O s t q p σ) (u : Quiet O s t q p σ)
    {d : Dual} {x : K} (mi : i ∈ O) (val : Dual.Valid σ i x d)
    (un : Reduces O (s^a*t^b*x) 0) (re im : Term55)
    (ok : low q p a b ((runCode re).plus d.re.neg)=true)
    (oi : low q p a b ((runCode im).plus d.im.neg)=true) :
    Reduces O (s^a*t^b*(pval σ re+i*pval σ im)) 0 := by
  obtain ⟨c,v,rc,rv,rfl⟩ := val
  have m := take_small g u ((pval_spec σ g.nz re).plus rc.neg) ok
  have n := take_small g u ((pval_spec σ g.nz im).plus rv.neg) oi
  convert saddW1f (saddW1f m (smulW1f n mi)) un using 1
  ring

end QSR.Integration.Ord.AxisField.Lower.ShearGd
