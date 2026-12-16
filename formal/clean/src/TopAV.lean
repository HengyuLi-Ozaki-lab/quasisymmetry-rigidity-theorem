import LowAV
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.EulerAV
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {i j k l : ℤ} {n p : ℕ} {x y a b c d f r s : ResidueField O}

structure Top (h : Ready u m) (O : ValuationSubring K) (η : K) (k : ℤ) (x a b : ResidueField O) : Prop where
  hi : Eigen h O η k a
  lo : Eigen h O η (k-1) b
  rem : Low h O η (k-1) (x-a-b)

theorem Eigen.top (hx : Eigen h O η i x) : Top h O η i x x 0 :=
  ⟨hx,Eigen.zero _ _ _ _,by rw [sub_self,sub_zero];exact Low.zero _ _ _ _⟩

namespace Top

theorem zero (h : Ready u m) (O : ValuationSubring K) (η : K) (i : ℤ) :
    Top h O η i 0 0 0 := (Eigen.zero _ _ _ _).top

theorem nat (h : Ready u m) (O : ValuationSubring K) (η : K) (n : ℕ) :
    Top h O η 0 (n:ResidueField O) n 0 := (Eigen.nat _ _ _ _).top

theorem fix (px : Pair74 h O η 1 x 0) : Top h O η 0 x x 0 := (Eigen.cst px).top

theorem change (hx : Top h O η i x a b) (ha : a=c) (hb : b=d) : Top h O η i x c d := by
  rw [← ha,←hb]
  exact hx

theorem bound (hx : Top h O η i x a b) : Low h O η (i+1) x := by
  have k := ((hx.rem.extend (by omega : i-1 ≤ i+1)).add (hx.lo.low (by omega))).add (hx.hi.low (by omega))
  rwa [sub_add_cancel,sub_add_cancel] at k

theorem up (hx : Top h O η i x a b) : Top h O η (i+1) x 0 a := by
  have k := (hx.rem.extend (by omega : i-1 ≤ i)).add (hx.lo.low (by omega))
  rw [sub_add_cancel] at k
  exact ⟨Eigen.zero _ _ _ _,by simpa using hx.hi,by simpa using k⟩

theorem raise (hx : Top h O η i x a b) (k : ℤ) (lt : i+1<k) : Top h O η k x 0 0 := by
  exact ⟨Eigen.zero _ _ _ _,Eigen.zero _ _ _ _,by rw [sub_zero,sub_zero];exact hx.bound.extend (by omega)⟩

theorem add (hx : Top h O η i x a b) (hy : Top h O η i y c d) :
    Top h O η i (x+y) (a+c) (b+d) := by
  refine ⟨hx.hi.add hy.hi,hx.lo.add hy.lo,?_⟩
  convert hx.rem.add hy.rem using 1
  ring

theorem neg (hx : Top h O η i x a b) : Top h O η i (-x) (-a) (-b) := by
  refine ⟨hx.hi.neg,hx.lo.neg,?_⟩
  convert hx.rem.neg using 1
  ring

theorem sub (hx : Top h O η i x a b) (hy : Top h O η i y c d) :
    Top h O η i (x-y) (a-c) (b-d) := by
  simp only [sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : Top h O η i x a b) (hy : Top h O η j y c d) :
    Top h O η (i+j) (x*y) (a*c) (a*d+b*c) := by
  have e1 := hx.hi.mul hy.lo
  have e2 := hx.lo.mul hy.hi
  rw [show i+(j-1)=i+j-1 by omega] at e1
  rw [show i-1+j=i+j-1 by omega] at e2
  refine ⟨hx.hi.mul hy.hi,e1.add e2,?_⟩
  have v := (hx.lo.mul hy.lo).low (by omega : i-1+(j-1) < i+j-1)
  have q := v.add ((hx.hi.mulLow hy.rem).extend (by omega))
  have s := q.add ((hx.lo.mulLow hy.rem).extend (by omega))
  have k := s.add ((hx.rem.mul hy.bound).extend (by omega))
  convert k using 1
  ring

theorem times (hx : Top h O η i x a b) (hy : Eigen h O η j y) :
    Top h O η (i+j) (x*y) (a*y) (b*y) := by
  exact (hx.mul hy.top).change rfl (by ring)

theorem div (hx : Top h O η i x a b) (hy : Eigen h O η j y) :
    Top h O η (i-j) (x/y) (a/y) (b/y) := by
  simp only [div_eq_mul_inv,sub_eq_add_neg]
  exact hx.times hy.inv

theorem pow (hx : Top h O η i x a b) (n : ℕ) :
    Top h O η (i*n) (x^n) (a^n) (n*a^(n-1)*b) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,mul_zero,zero_mul]
    simpa using Top.nat h O η 1
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,pow_succ]
    refine (ih.mul hx).change (pow_succ _ _).symm ?_
    cases n with
    | zero => norm_num
    | succ n => simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ];ring

theorem deriv (co : ConstantsIn O) (g : Tangent69 h O η)
    (hx : Top h O η i x a b) (p : Pair74 h O η 1 x y) :
    Top h O η i y (4*i*a) (4*(↑(i-1 : ℤ))*b) := by
  have ha := ((Eigen.coeff h O η co i).mul hx.hi)
  have hb := ((Eigen.coeff h O η co (i-1)).mul hx.lo)
  rw [zero_add] at ha hb
  refine ⟨ha,hb,hx.rem.der co g ?_⟩
  simpa only [sub_eq_add_neg] using (p.add (negPair74 hx.hi)).add (negPair74 hx.lo)

theorem unique (co : ConstantsIn O) (g : Tangent69 h O η)
    (hx : Top h O η i x a b) (hy : Top h O η i x c d) : a=c ∧ b=d := by
  have s := hx.sub hy
  have l := s.rem
  rw [sub_self,zero_sub] at l
  have m := l.extend (by omega : i-1 ≤ i)
  have e := m.add (s.lo.low (by omega))
  rw [sub_add_cancel] at e
  have f := e.independent co g s.hi.neg
  rw [neg_eq_zero,sub_eq_zero] at f
  rw [f,sub_self,neg_zero,zero_sub] at l
  have u := l.independent co g s.lo.neg
  exact ⟨f,sub_eq_zero.mp (neg_eq_zero.mp u)⟩

end Top
end QSR.Integration.Ord.AxisField.Lower.EulerAV
