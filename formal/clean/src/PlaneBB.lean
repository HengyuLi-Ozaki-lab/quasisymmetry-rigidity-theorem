import ResultantBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

variable {F : Type} [_root_.Field F] [CharZero F] {x y z a : F}

theorem planeBBB (x y a : F) :
    initialB.eval (varsBB x y (2*a) a) = -2592*y*(x-y)*(4*a-x^2+2*x*y) := by
  simp only [initialB,mul_evalBB,add_evalBB,powHW1j_evalBB,lit_evalBB,atom_evalBB,varsBB0,
    varsBB1,varsBB2,varsBB3,Int.cast_ofNat,Int.cast_one,Int.cast_neg]
  ring

theorem topCBB (x a : F) :
    initialC.eval (varsBB x 0 (2*a) a) = 1728*(4*a-x^2)*(12*a^2+6*a*x^2-x^4) := by
  simp only [initialC,mul_evalBB,add_evalBB,powHW1j_evalBB,lit_evalBB,atom_evalBB,varsBB0,
    varsBB1,varsBB2,varsBB3,Int.cast_ofNat,Int.cast_one,Int.cast_neg]
  ring

theorem topFBB (x a : F) :
    initialF.eval (varsBB x 0 (2*a) a) = -432*x*(4*a-x^2)*(1272*a^2-18*a*x^2-19*x^4) := by
  simp only [initialF,mul_evalBB,add_evalBB,powHW1j_evalBB,lit_evalBB,atom_evalBB,varsBB0,
    varsBB1,varsBB2,varsBB3,Int.cast_ofNat,Int.cast_one,Int.cast_neg]
  ring

theorem crossCBB (x a : F) :
    initialC.eval (varsBB x x (2*a) a) = 20736*a*(a+4*x^2)*(4*a+x^2) := by
  simp only [initialC,mul_evalBB,add_evalBB,powHW1j_evalBB,lit_evalBB,atom_evalBB,varsBB0,
    varsBB1,varsBB2,varsBB3,Int.cast_ofNat,Int.cast_one,Int.cast_neg]
  ring

theorem crossFBB (x a : F) :
    initialF.eval (varsBB x x (2*a) a) = -5184*a*x*(4*a+x^2)*(124*a+205*x^2) := by
  simp only [initialF,mul_evalBB,add_evalBB,powHW1j_evalBB,lit_evalBB,atom_evalBB,varsBB0,
    varsBB1,varsBB2,varsBB3,Int.cast_ofNat,Int.cast_one,Int.cast_neg]
  ring

theorem noTopBB {x a : F} (k : 4*a-x^2≠0) (r : LocusBB x 0 (2*a) a) : False := by
  have c := r.r6
  have f := r.r7
  rw [topCBB] at c
  rw [topFBB] at f
  have h := (mul_eq_zero.mp c).resolve_left (mul_ne_zero (by norm_num) k)
  have nx : x≠0 := by
    intro n
    rw [n] at h k
    simp only [zero_pow (by decide : 2≠0),zero_pow (by decide : 4≠0),mul_zero,add_zero,sub_zero] at h k
    have na : a ≠ 0 := fun n => k (by rw [n,mul_zero])
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ na)) h
  have j := (mul_eq_zero.mp f).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) nx) k)
  have z : 654*a = 87*x^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 nx)
    linear_combination 106*h-j
  have w : (12*87^2+6*87*654-654^2)*x^4=0 := by
    linear_combination 654^2*h-(12*(654*a+87*x^2)+6*654*x^2)*z
  exact (mul_ne_zero (by norm_num) (pow_ne_zero _ nx)) w

theorem LocusBB.leaves (r : LocusBB x y z a) :
    z=2*a ∧ ((a=0 ∧ x*(x-y)*(x-2*y)=0) ∨
      (a≠0 ∧ 4*a-x^2+2*x*y=0)) := by
  have e := r.shift
  refine ⟨e,?_⟩
  subst z
  by_cases p : 4*a-x^2+2*x*y=0
  · by_cases na : a=0
    · left
      refine ⟨na,?_⟩
      rw [na] at p
      linear_combination -(x-y)*p
    · exact Or.inr ⟨na,p⟩
  have t := r.r4
  rw [planeBBB] at t
  have s := (mul_eq_zero.mp t).resolve_right p
  rcases mul_eq_zero.mp s with e|e
  · have n := (mul_eq_zero.mp e).resolve_left (by norm_num)
    subst y
    rw [mul_zero,add_zero] at p
    exact False.elim (noTopBB p r)
  · have xy := sub_eq_zero.mp e
    subst y
    left
    refine ⟨?_,by ring⟩
    have c := r.r6
    have f := r.r7
    rw [crossCBB] at c
    rw [crossFBB] at f
    have k : 4*a+x^2≠0 := by convert p using 1;ring
    by_contra na
    have t := (mul_eq_zero.mp ((mul_eq_zero.mp c).resolve_right k)).resolve_left
      (mul_ne_zero (by norm_num) na)
    have nx : x≠0 := by
      intro u;apply na;simpa only [u,zero_pow (by decide : 2≠0),mul_zero,add_zero] using t
    have b := (mul_eq_zero.mp f).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) na) nx) k)
    apply (mul_ne_zero (show (291:F)≠0 from by norm_num) (pow_ne_zero 2 nx))
    linear_combination 124*t-b

end QSR.Integration.Ord.AxisField.Lower.OriginAS
