import Mask0ah
import Pull0ah
import Final0ag
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 840000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}
open EndW0r Time0s Time0t
variable {z : K} {a b l p q rk κ ξ J d v C D T : ResidueField O}

noncomputable def grid {F : Type} [Field F] (a b l w p q rk B T J d v C D i : F) (j : ℕ) : F :=
  if j=0 then 1 else if j=2 then a else if j=3 then b else if j=4 then l else if j=5 then w else
  if j=6 then p else if j=7 then q else if j=8 then rk else if j=10 then B else if j=11 then T else
  if j=12 then J else if j=13 then d else if j=14 then v else if j=15 then C else if j=16 then D else
  if j=17 then i else 0

structure Locus (h : Ready u m) (O : ValuationSubring K) (e i : K)
    (ι ξ J d v : ResidueField O) : Prop extends Rotation h i where
  co : ConstantsIn O
  hk : Reduces O (k h) 0
  me : e∈intrinsic h
  ne : e≠0
  te : Reduces O e 0
  lg : LogW1e h O e
  still : Still75 h O e
  ri : Reduces O i ι
  re : Reduces O (δ e) (-J)
  rx : Reduces O (e*X h) (-(d/2))
  rz : Reduces O (e*ShearGd.Z h i) (-v)
  bk : Reduces O (k h^2/e) ξ

noncomputable def scaler (k e z : K) := k^(-2:ℤ)*e^(2:ℤ)*z^(-1:ℤ)
structure Strip (h : Ready u m) (O : ValuationSubring K) (e i z : K) (n : ℕ)
    (ι ξ T J d v C D : ResidueField O) : Prop extends Locus h O e i ι ξ J d v where
  nz : z≠0
  mz : z∈intrinsic h
  rz0 : Reduces O (e^(2+n)/z) T
  dy : Reduces O (e*δ (scaler (k h) e z)/(scaler (k h) e z)) (-(D-d))
  qt : Reduces O (scaler (k h) e z*Vt h i) C

variable {n : ℕ}
theorem Locus.sqi (g : Locus h O e i ι ξ J d v) : ι^2= -1 := by
  have eq := g.ri.pow 2
  rw [g.sq] at eq
  exact eq.unique (Reduces.one O).neg

noncomputable def label (co : ConstantsIn O) (w : ℝ) : ResidueField O := putConstant co (w:ℂ)

noncomputable def values (g : Strip h O e i z n ι ξ T J d v C D) (r : Remaining) :=
  grid (label g.co m.a) (label g.co m.b) (label g.co m.lam) (label g.co r.K₀)
    (label g.co (r.p₂ 0)) (label g.co (r.p₂ 1)) (label g.co (r.p₂ 2)) ξ T J d v C D ι

theorem jets (g : Locus h O e i ι ξ J d v) {γ w : K} {ρ : ℕ → ResidueField O}
    {D0 C0 : PackT.Data} {D C : ResidueField O}
    (mg : γ∈intrinsic h) (ng : γ≠0) (mw : w∈intrinsic h)
    (dg : Reduces O (e*δ γ/γ) (-D)) (c0 : Reduces O (γ*w) C)
    (hc : Correct ρ C C0) (hd : Correct ρ D D0) (hj : ρ 12=J)
    (j : ℕ) : Image O ρ (γ*e^j*δ^[j] w) (sweep D0 C0 j) := by
  have mw' (j : ℕ) : δ^[j] w∈intrinsic h := by
    induction j with
    | zero => exact mw
    | succ j ih => rw [Function.iterate_succ_apply'];exact intrinsic_stable h _ ih
  have slope (j : ℕ) : Reduces O (e*δ (γ*e^j)/(γ*e^j)) (-(D+j*J)) := by
    have n0 : Reduces O (j:K) (j:ResidueField O) := by simpa only [map_natCast] using g.co.specialize (j:ℂ)
    have ne := g.ne
    convert dg.add (n0.mul g.re) using 1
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
    have code : Correct ρ J (.atom 12) := hj ▸ Correct.atom ρ 12
    exact ⟨_,jetW1i h g.still (mul_mem mg (pow_mem g.me _))
      (mul_ne_zero ng (pow_ne_zero _ g.ne)) (mw' j) (slope j) ru,
      (hd.plus ((Correct.lit ρ j).mul code)).mul cu⟩

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
