import Sample0an
import Chart0an
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Finite0an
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
open Double0aj (Z₂ N P lawZ memP memN records falling tag tag_ne)
variable {β : ℚ} {l : ℕ} {C T α : ResidueField O}

structure Level (h : Ready u m) (O : ValuationSubring K) (s i t : K)
    (ι : ResidueField O) (β : ℚ) (T α : ResidueField O) : Prop
    extends Sample h O s i ι β where
  mt : t∈intrinsic h
  nt : t≠0
  tt : Reduces O t 0
  rs : Reduces O (s^1/t) T
  dt : Reduces O (s*δ t/t) α
  rp : Reduces O (s*P h i/t) 1

theorem Sample.high (g : Sample h O s i ι β) (bad : ¬Reduces O (P h i) 0) :
    ∃ T α, Level h O s i (s*P h i) ι β T α := by
  have np : P h i≠0 := by intro n;rw [n] at bad;exact bad (Reduces.zero O)
  have nt := mul_ne_zero g.ns np
  have mt := mul_mem g.ms (memP g.toRotation)
  have inv : (P h i)⁻¹∈O := by
    by_contra v
    exact bad ((small_iff np).mpr v)
  refine ⟨(residue O ⟨_,inv⟩),_,g,mt,nt,g.mp,?_,Reduces.self (⟨_,g.lg _ mt⟩:O),?_⟩
  · rw [pow_one,div_mul_eq_div_div,div_self g.ns,one_div]
    exact Reduces.self (⟨_,inv⟩:O)
  rw [div_self nt];exact Reduces.one O

noncomputable def Level.data (g : Level h O s i t ι β T α) (r : Remaining) :=
  records (label g.co m.a) (label g.co m.b) (label g.co m.lam) (label g.co r.K₀)
    (label g.co (r.p₂ 0)) (label g.co (r.p₂ 1)) (label g.co (r.p₂ 2)) α β 1 T ι

theorem Level.jets (g : Level h O s i t ι β T α) {γ w : K} {ρ : ℕ → ResidueField O}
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

theorem Level.pjets (g : Level h O s i t ι β T α) (r : Remaining)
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
    (show Reduces O (s/t*P h i) 1 by rw [div_mul_eq_mul_div];exact g.rp)
    (Correct.atom (g.data r) 11) rfl j

theorem Level.njets (g : Level h O s i t ι β T α) (r : Remaining)
    (j : ℕ) : Image O (g.data r) ((N h i)⁻¹*s^j*δ^[j] (N h i))
      (falling 10 (.lit 1) j) := by
  have nz := g.nz
  have ds : Reduces O (s*δ (N h i)⁻¹/(N h i)⁻¹)
      (-((β:ResidueField O)-1)) := by
    convert g.dz.neg using 1
    rw [Derivation.leibniz_inv,smul_eq_mul]
    field_simp
    ring
  have code : Correct (g.data r) 1 (.lit 1) := by
    simpa only [Nat.cast_one] using Correct.lit (g.data r) 1
  exact g.jets (inv_mem (memN g.toRotation)) (inv_ne_zero nz) (memN g.toRotation) ds
    (show Reduces O ((N h i)⁻¹*N h i) 1 by rw [inv_mul_cancel₀ nz];exact Reduces.one O) code rfl j

end QSR.Integration.Ord.AxisField.Lower.Finite0an
