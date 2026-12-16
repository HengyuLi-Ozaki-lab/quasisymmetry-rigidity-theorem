import ToolsAV
import FinalAB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack EulerAV
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 680000000
set_option maxRecDepth 184000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {i j k : ℤ} {n p : ℕ} {x y a b c d f r s : ResidueField O}
theorem separate (co : ConstantsIn O) (g : LogW1e h O η)
    (hx : EulerAV.Low h O η k x) (ex : Eigen h O η k x) : x=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨n,sm⟩ := hx
  induction n generalizing x with
  | zero => cases sm; rfl
  | succ n ih =>
    cases sm with
    | @cons _ i a b lt ha low =>
      obtain ⟨d,db,p⟩ := low.weighted co i
      have e := Pair74.uniqueLogW1e g (Pair74.add ha db) ex
      have ident : d-4*i*b=(4*k-4*i)*(a+b) := by linear_combination e
      rw [ident] at p
      have f := ((Eigen.coeff h O η co k).add (Eigen.coeff h O η co i).neg).mul ex
      rw [zero_add,←sub_eq_add_neg] at f
      have res := ih f p
      have no : (4:ResidueField O)*k-4*i≠0 := by
        rw [←mul_sub]
        exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (by exact_mod_cast ne_of_gt lt))
      exact (mul_eq_zero.mp res).resolve_left no


structure Beam (h : Ready u m) (O : ValuationSubring K) (η : K) (k : ℤ) (x a : ResidueField O) :
    Prop where
  first : Eigen h O η k a
  tail : EulerAV.Low h O η k (x-a)

theorem ray (e : Eigen h O η i x) : Beam h O η i x x :=
  ⟨e,by rw [sub_self];exact EulerAV.Low.zero _ _ _ _⟩

theorem Beam.bound (e : Beam h O η i x a) : EulerAV.Low h O η (i+1) x := by
  have t := (e.tail.extend (by omega : i ≤ i+1)).add (e.first.low (by omega : i < i+1))
  rwa [sub_add_cancel] at t

theorem Beam.weaken (e : Beam h O η i x a) (k : ℤ) (l : i < k) : Beam h O η k x 0 :=
  ⟨Eigen.zero _ _ _ _,by rw [sub_zero];exact e.bound.extend (by omega)⟩

theorem Beam.void (e : Beam h O η i x a) (co : ConstantsIn O)
    (g : LogW1e h O η) (z : x=0) : a=0 := by
  have t := e.tail
  rw [z,zero_sub] at t
  exact neg_eq_zero.mp (separate co g t e.first.neg)

theorem Beam.add (e : Beam h O η i x a) (v : Beam h O η i y b) :
    Beam h O η i (x+y) (a+b) :=
  ⟨e.first.add v.first,by rw [add_sub_add_comm]; exact e.tail.add v.tail⟩

theorem Beam.minus (e : Beam h O η i x a) (v : Beam h O η i y b) :
    Beam h O η i (x-y) (a-b) :=
  ⟨e.first.sub v.first,by rw [sub_sub_sub_comm]; exact e.tail.sub v.tail⟩

theorem Beam.neg (e : Beam h O η i x a) :
    Beam h O η i (-x) (-a) :=
  ⟨e.first.neg,by convert e.tail.neg using 1;ring⟩

theorem Beam.mul (e : Beam h O η i x a) (v : Beam h O η j y b) :
    Beam h O η (i+j) (x*y) (a*b) := by
  refine ⟨e.first.mul v.first,?_⟩
  have l := (e.tail.mul v.bound).extend (by omega : i+(j+1)-1 ≤ i+j)
  convert l.add (e.first.mulLow v.tail) using 1
  ring

theorem Beam.pow (e : Beam h O η i x a) (n : ℕ) :
    Beam h O η (i*n) (x^n) (a^n) := by
  induction n with
  | zero => simp only [pow_zero,Nat.cast_zero,mul_zero]; exact ray (Eigen.one h O η)
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul e

theorem Beam.div (e : Beam h O η i x a) (v : Eigen h O η j y) :
    Beam h O η (i-j) (x/y) (a/y) := by
  rw [sub_eq_add_neg,div_eq_mul_inv,div_eq_mul_inv]
  exact e.mul (ray v.inv)

theorem Beam.addLow (e : Beam h O η i x a) (v : Beam h O η j y b) (l : j < i) :
    Beam h O η i (x+y) a := by
  simpa only [add_zero] using e.add (v.weaken _ l)

theorem Beam.subLow (e : Beam h O η i x a) (v : Beam h O η j y b) (l : j < i) :
    Beam h O η i (x-y) a := by
  simpa only [sub_zero] using e.minus (v.weaken _ l)

end QSR.Integration.Ord.AxisField.Lower.Bounded1
