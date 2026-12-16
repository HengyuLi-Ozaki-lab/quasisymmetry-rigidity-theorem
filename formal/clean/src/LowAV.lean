import DefsAV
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

def Eigen (h : Ready u m) (O : ValuationSubring K) (η : K) (k : ℤ) (x : ResidueField O) :=
  Pair74 h O η 1 x ((4*k)*x)

theorem Eigen.zero (h : Ready u m) (O : ValuationSubring K) (η : K) (k : ℤ) :
    Eigen h O η k 0 := by
  unfold Eigen
  rw [mul_zero]
  simpa using CubicI.pn h O η 0

theorem Eigen.cst (p : Pair74 h O η 1 x 0) : Eigen h O η 0 x := by
  simpa [Eigen] using p

theorem Eigen.nat (h : Ready u m) (O : ValuationSubring K) (η : K) (n : ℕ) :
    Eigen h O η 0 (n:ResidueField O) := .cst (CubicI.pn _ _ _ _)

theorem Eigen.coeff (h : Ready u m) (O : ValuationSubring K) (η : K) (co : ConstantsIn O) (i : ℤ) :
    Eigen h O η 0 ((4*i):ResidueField O) := by
  have h₄ : Eigen h O η 0 4 := by simpa using Eigen.nat h O η 4
  have hᵢ : Eigen h O η 0 (i:ResidueField O) := by
    apply Eigen.cst
    simpa only [map_intCast] using (Pair74.cst (h:=h) (η:=η) co (i:ℂ))
  unfold Eigen at *
  convert h₄.times hᵢ using 1
  push_cast
  ring

theorem Eigen.add (hx : Eigen h O η i x) (hy : Eigen h O η i y) :
    Eigen h O η i (x+y) := by
  unfold Eigen at *
  rw [mul_add]
  exact hx.add hy

theorem Eigen.neg (hx : Eigen h O η i x) : Eigen h O η i (-x) := by
  unfold Eigen at *
  rw [mul_neg]
  exact negPair74 hx

theorem Eigen.mul (hx : Eigen h O η i x) (hy : Eigen h O η j y) :
    Eigen h O η (i+j) (x*y) := by
  unfold Eigen at *
  convert hx.times hy using 1
  push_cast
  ring

theorem Eigen.inv (hx : Eigen h O η i x) : Eigen h O η (-i) (x⁻¹) := by
  by_cases ex : x=0
  · rw [ex,inv_zero]
    exact Eigen.zero _ _ _ _
  have one : Pair74 h O η 1 1 0 := by simpa using CubicI.pn h O η 1
  unfold Eigen at *
  convert divPair79 one hx ex using 1 <;> push_cast <;> field_simp <;> ring

theorem Eigen.pow (hx : Eigen h O η i x) (n : ℕ) :
    Eigen h O η (i*n) (x^n) := by
  induction n with
  | zero => simp only [Nat.cast_zero,mul_zero,pow_zero]; simpa using Eigen.nat h O η 1
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul hx

inductive LowerSum (h : Ready u m) (O : ValuationSubring K) (η : K) (k : ℤ) : ℕ → ResidueField O → Prop
  | nil : LowerSum h O η k 0 0
  | cons {p : ℕ} {i : ℤ} {a x : ResidueField O} (less : i<k) (head : Eigen h O η i a)
      (tail : LowerSum h O η k p x) : LowerSum h O η k (p+1) (a+x)

def Low (h : Ready u m) (O : ValuationSubring K) (η : K) (k : ℤ) (x : ResidueField O) :=
  ∃ p, LowerSum h O η k p x

theorem Low.zero (h : Ready u m) (O : ValuationSubring K) (η : K) (k : ℤ) :
    Low h O η k 0 := ⟨0,.nil⟩

theorem Eigen.low (hx : Eigen h O η i x) (lt : i < k) : Low h O η k x := by
  simpa only [add_zero] using
    (show Low h O η k (x+0) from ⟨1,.cons lt hx .nil⟩)

theorem Low.extend (hx : Low h O η i x) (le : i ≤ j) : Low h O η j x := by
  obtain ⟨n,a⟩ := hx
  refine ⟨n,?_⟩
  induction a with
  | nil => exact .nil
  | cons lt h _ ih => exact .cons (lt_of_lt_of_le lt le) h ih

theorem Low.add (hx : Low h O η i x) (hy : Low h O η i y) : Low h O η i (x+y) := by
  obtain ⟨n,a⟩ := hx
  induction a with
  | nil => rwa [zero_add]
  | cons lt ha _ ih =>
    obtain ⟨n,b⟩ := ih
    rw [add_assoc]
    exact ⟨n+1,.cons lt ha b⟩

theorem Eigen.mulLow (hx : Eigen h O η i x) (hy : Low h O η j y) :
    Low h O η (i+j) (x*y) := by
  obtain ⟨n,a⟩ := hy
  induction a with
  | nil => rw [mul_zero]; exact Low.zero _ _ _ _
  | cons lt ha _ ih =>
    rw [mul_add]
    exact ((hx.mul ha).low (by omega)).add ih

theorem Low.mul (hx : Low h O η i x) (hy : Low h O η j y) :
    Low h O η (i+j-1) (x*y) := by
  obtain ⟨n,a⟩ := hx
  induction a with
  | nil => rw [zero_mul];exact Low.zero _ _ _ _
  | cons lt ha _ ih =>
    rw [add_mul]
    exact ((ha.mulLow hy).extend (by omega)).add ih

theorem Low.neg (hx : Low h O η i x) : Low h O η i (-x) := by
  have hn : Eigen h O η 0 (-1) := (show Eigen h O η 0 1 by simpa using Eigen.nat h O η 1).neg
  simpa using hn.mulLow hx

theorem Low.sub (hx : Low h O η i x) (hy : Low h O η i y) : Low h O η i (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem LowerSum.weighted (co : ConstantsIn O) (hx : LowerSum h O η k n x) (i : ℤ) :
    ∃ d, Pair74 h O η 1 x d ∧ LowerSum h O η k n (d-4*i*x) := by
  induction hx with
  | nil =>
    refine ⟨0,by simpa using CubicI.pn h O η 0,?_⟩
    rw [mul_zero,sub_zero]
    exact .nil
  | @cons p j a x lt ha _ ih =>
    obtain ⟨d,dp,ld⟩ := ih
    have head : Eigen h O η j ((4*j-4*i)*a) := by
      have f := ((Eigen.coeff h O η co j).add (Eigen.coeff h O η co i).neg).mul ha
      rwa [zero_add,←sub_eq_add_neg] at f
    refine ⟨4*j*a+d,Pair74.add ha dp,?_⟩
    rw [show 4*j*a+d-4*i*(a+x)=(4*j-4*i)*a+(d-4*i*x) by ring]
    exact .cons lt head ld

theorem Low.der (co : ConstantsIn O) (g : Tangent69 h O η)
    (hx : Low h O η k x) (dp : Pair74 h O η 1 x d) : Low h O η k d := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨f,hf,hq⟩ := hp.weighted co 0
  have e := Pair74.unique79 g hf dp
  simp only [e,Int.cast_zero,mul_zero,zero_mul,sub_zero] at hq
  exact ⟨p,hq⟩

theorem Low.independent (co : ConstantsIn O) (g : Tangent69 h O η)
    (hx : Low h O η k x) (ex : Eigen h O η k x) : x=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨n,sm⟩ := hx
  induction n generalizing x with
  | zero => cases sm; rfl
  | succ n ih =>
    cases sm with
    | @cons _ i a b lt ha low =>
      obtain ⟨d,db,p⟩ := low.weighted co i
      have e := Pair74.unique79 g (Pair74.add ha db) ex
      have ident : d-4*i*b=(4*k-4*i)*(a+b) := by linear_combination e
      rw [ident] at p
      have f := ((Eigen.coeff h O η co k).add (Eigen.coeff h O η co i).neg).mul ex
      rw [zero_add,←sub_eq_add_neg] at f
      have res := ih f p
      have no : (4:ResidueField O)*k-4*i≠0 := by
        rw [←mul_sub]
        exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (by exact_mod_cast ne_of_gt lt))
      exact (mul_eq_zero.mp res).resolve_left no

end QSR.Integration.Ord.AxisField.Lower.EulerAV
