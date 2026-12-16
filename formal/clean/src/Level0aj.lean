import Sample0aj
import Chart0aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 260000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}
open Time0s EndW0r Time0t
variable {β : ℚ} {l : ℕ} {C T α : ResidueField O}

structure Level (h : Ready u m) (O : ValuationSubring K) (s i t : K)
    (ι : ResidueField O) (β : ℚ) (l : ℕ) (C T α : ResidueField O) : Prop
    extends Sample h O s i ι β where
  mt : t∈intrinsic h
  nt : t≠0
  tt : Reduces O t 0
  rs : Reduces O (s^l/t) T
  dt : Reduces O (s*δ t/t) α
  rp : Reduces O (s*P h i/t) C

theorem Sample.high (g : Sample h O s i ι β) (bad : s*P h i/s^l∉O) :
    ∃ α, Level h O s i (s*P h i) ι β l 1 0 α := by
  have nt : s*P h i≠0 := by intro n;rw [n,zero_div] at bad;exact bad O.zero_mem
  have mt := mul_mem g.ms (memP g.toRotation)
  refine ⟨_,g,mt,nt,g.mp,?_,Reduces.self (⟨_,g.lg _ mt⟩:O),?_⟩
  · exact (small_iff (div_ne_zero (pow_ne_zero l g.ns) nt)).mpr (by rwa [inv_div])
  rw [div_self nt];exact Reduces.one O

theorem Sample.rest (g : Sample h O s i ι β) (hl : l≠0) (good : s*P h i/s^l∈O) :
    ∃ C, Level h O s i (s^l) ι β l C 1 l := by
  have ns := g.ns
  refine ⟨_,g,pow_mem g.ms _,pow_ne_zero l ns,?_,?_,?_,Reduces.self (⟨_,good⟩:O)⟩
  · simpa only [zero_pow hl] using g.ts.pow l
  · rw [div_self (pow_ne_zero l ns)];exact Reduces.one O
  have ll : Reduces O (l:K) (l:ResidueField O) := by simpa only [map_natCast] using g.co.specialize (l:ℂ)
  convert ll.mul g.ds using 1
  · cases l with
    | zero => contradiction
    | succ j =>
      rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,pow_succ]
      field_simp
      ring
  · rw [mul_one]

noncomputable def records {F : Type} [Field F] (a b l w p q rk α β C T i : F) (j : ℕ) : F :=
  if j=0 then 1 else if j=2 then a else if j=3 then b else if j=4 then l else if j=5 then w else
  if j=6 then p else if j=7 then q else if j=8 then rk else if j=9 then α else if j=10 then β else
  if j=11 then C else if j=12 then T else if j=13 then i else 0

noncomputable def Level.data (g : Level h O s i t ι β l C T α) (r : Remaining) :=
  records (label g.co m.a) (label g.co m.b) (label g.co m.lam) (label g.co r.K₀)
    (label g.co (r.p₂ 0)) (label g.co (r.p₂ 1)) (label g.co (r.p₂ 2)) α β C T ι

theorem Level.jets (g : Level h O s i t ι β l C T α) {γ w : K} {ρ : ℕ → ResidueField O}
    {d : ℕ} {C0 : PackT.Data} {D C : ResidueField O}
    (mg : γ∈intrinsic h) (ng : γ≠0) (mw : w∈intrinsic h)
    (dg : Reduces O (s*δ γ/γ) (-(D-1))) (c0 : Reduces O (γ*w) C)
    (hc : Correct ρ C C0) (hd : ρ d=D)
    (j : ℕ) : Image O ρ (γ*s^j*δ^[j] w) (falling d C0 j) := by
  have mw' (j : ℕ) : δ^[j] w∈intrinsic h := by
    induction j with
    | zero => exact mw
    | succ j ih => rw [Function.iterate_succ_apply'];exact intrinsic_stable h _ ih
  have slope (j : ℕ) : Reduces O (s*δ (γ*s^j)/(γ*s^j)) (-(D-(j+1))) := by
    have n0 : Reduces O (j:K) (j:ResidueField O) := by simpa only [map_natCast] using g.co.specialize (j:ℂ)
    have ns := g.ns
    convert dg.add (n0.mul g.ds) using 1
    · cases j with
      | zero => simp only [pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero]
      | succ j =>
        rw [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,smul_eq_mul,
          nsmul_eq_mul,Nat.add_sub_cancel,pow_succ]
        field_simp
        ring
    · ring
  induction j with
  | zero => rw [pow_zero,mul_one,Function.iterate_zero_apply];exact ⟨_,c0,hc⟩
  | succ j ih =>
    obtain ⟨u,ru,cu⟩ := ih
    rw [Function.iterate_succ_apply',pow_succ,←mul_assoc]
    have code : Correct ρ (D-(j+1)) ((PackT.Data.atom d).plus (PackT.Data.lit (j+1)).neg) := by
      rw [sub_eq_add_neg,←hd,←Nat.cast_succ]
      exact (Correct.atom ρ d).plus (Correct.lit ρ (j+1)).neg
    exact ⟨_,jetW1i h g.still (mul_mem mg (pow_mem g.ms _))
      (mul_ne_zero ng (pow_ne_zero _ g.ns)) (mw' j) (slope j) ru,code.mul cu⟩

theorem Level.pjets (g : Level h O s i t ι β l C T α) (r : Remaining)
    (j : ℕ) : Image O (g.data r) (s/t*s^j*δ^[j] (P h i)) (falling 9 (.atom 11) j) := by
  have ns := g.ns
  have nt := g.nt
  have ds : Reduces O (s*δ (s/t)/(s/t)) (-(α-1)) := by
    convert g.ds.sub g.dt using 1
    · rw [div_eq_mul_inv s t,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,smul_eq_mul,smul_eq_mul]
      field_simp
      ring
    · ring
  exact g.jets (div_mem g.ms g.mt) (div_ne_zero ns nt) (memP g.toRotation) ds
    (show Reduces O (s/t*P h i) C by rw [div_mul_eq_mul_div];exact g.rp)
    (Correct.atom (g.data r) 11) rfl j

theorem Level.njets (g : Level h O s i t ι β l C T α) (r : Remaining)
    (j : ℕ) : Image O (g.data r) ((ShearGd.Z h i)⁻¹*s^j*δ^[j] (N h i))
      (falling 10 ((PackT.Data.atom 10).plus (PackT.Data.lit 1).neg) j) := by
  have nz := g.nz
  have ds : Reduces O (s*δ (ShearGd.Z h i)⁻¹/(ShearGd.Z h i)⁻¹)
      (-((β:ResidueField O)-1)) := by
    convert g.dz.neg using 1
    rw [Derivation.leibniz_inv,smul_eq_mul]
    field_simp
    ring
  have code : Correct (g.data r) ((β:ResidueField O)-1)
      ((PackT.Data.atom 10).plus (PackT.Data.lit 1).neg) := by
    rw [sub_eq_add_neg,←Nat.cast_one]
    exact (Correct.atom (g.data r) 10).plus (Correct.lit (g.data r) 1).neg
  exact g.jets (inv_mem g.mz) (inv_ne_zero nz) (memN g.toRotation) ds
    (show Reduces O ((ShearGd.Z h i)⁻¹*N h i) ((β:ResidueField O)-1) by
      rw [inv_mul_eq_div];exact g.qn) code rfl j

end QSR.Integration.Ord.AxisField.Lower.Double0aj
