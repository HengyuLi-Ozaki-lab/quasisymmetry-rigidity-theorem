import Data66
import Linear66

/-! The specialization of the ten projected rows gives the rational
matrix after weighting the four shear directions by the nonzero q. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 28000000
set_option maxRecDepth 20000

variable {F : Type} [Field F]

theorem Form66.readAtom (ρ : ℕ → F) (i : ℕ) :
    Form66.eval ρ (.atom i) = ρ i := rfl

theorem Form66.readLit (ρ : ℕ → F) (z : ℤ) :
    Form66.eval ρ (.lit z) = (z:F) := rfl

theorem Form66.readMul (ρ : ℕ → F) (x y : Form66) :
    Form66.eval ρ (.mul x y) = x.eval ρ * y.eval ρ := rfl

theorem Form66.readAdd (ρ : ℕ → F) (x y : Form66) :
    Form66.eval ρ (.add x y) = x.eval ρ + y.eval ρ := rfl

theorem Form66.readPow (ρ : ℕ → F) (x : Form66) (i : ℕ) :
    Form66.eval ρ (.pow x i) = x.eval ρ ^ i := rfl

variable [CharZero F]

theorem equations66 (ρ : ℕ → F) (y : Fin 10 → F)
    (r0 : ρ 0 = 1) (r1 : ρ 1 = 0) (r17 : ρ 17 = 1) (r18 : ρ 18 = 1)
    (r19 : ρ 19 = y 1) (r20 : ρ 20 = y 3) (r21 : ρ 21 = y 5) (r22 : ρ 22 = y 7)
    (_r23 : ρ 23 = 0) (r25 : ρ 25 = y 2) (r26 : ρ 26 = y 4) (r27 : ρ 27 = y 6)
    (r28 : ρ 28 = y 8) (nz : ρ 2 ≠ 0) (q2 : (ρ 24)^2 = -4)
    (hP0 : row66P0.limit ρ y) (hP1 : row66P1.limit ρ y)
    (hP2 : row66P2.limit ρ y) (hP3 : row66P3.limit ρ y)
    (hH0 : row66H0.limit ρ y) (hH1 : row66H1.limit ρ y) (hH2 : row66H2.limit ρ y)
    (hG0 : row66G0.limit ρ y) (hB0 : row66B0.limit ρ y) (hB1 : row66B1.limit ρ y) :
    ∀ i, y i = 0 := by
  have qn : ρ 24 ≠ 0 := by
    intro eq
    rw [eq] at q2
    norm_num at q2
  have q3 : (ρ 24)^3 = -4*ρ 24 := by rw [pow_succ,q2]
  have q4 : (ρ 24)^4 = 16 := by
    rw [show (4:ℕ)=2*2 from rfl,pow_mul,q2]
    norm_num
  let t : Fin 10 → F := ![y 0,y 1,ρ 24*y 2,y 3,ρ 24*y 4,y 5,ρ 24*y 6,y 7,ρ 24*y 8,y 9]
  have lin : Linear66 (ρ 2) (ρ 3) (ρ 4) t := by
    have t0 : t 0 = y 0 := rfl
    have t1 : t 1 = y 1 := rfl
    have t2 : t 2 = ρ 24*y 2 := rfl
    have t3 : t 3 = y 3 := rfl
    have t4 : t 4 = ρ 24*y 4 := rfl
    have t5 : t 5 = y 5 := rfl
    have t6 : t 6 = ρ 24*y 6 := rfl
    have t7 : t 7 = y 7 := rfl
    have t8 : t 8 = ρ 24*y 8 := rfl
    have t9 : t 9 = y 9 := rfl
    simp only [Linear66,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp only [Row66.limit,row66P0,Form66.readAtom,Form66.readLit,Form66.readMul,
        Form66.readAdd,Form66.readPow,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,
        r0,r1,r17,r18,r19,r20,r21,r22,r25,r26,r27,r28,q2,q3,q4,zero_pow,
        Nat.succ_ne_zero,zero_mul,mul_zero,one_pow,mul_one,one_mul,zero_add,add_zero] at hP0
      linear_combination hP0
    · simp only [Row66.limit,row66P1,Form66.readAtom,Form66.readLit,Form66.readMul,
        Form66.readAdd,Form66.readPow,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,
        r0,r1,r17,r18,r19,r20,r21,r22,r25,r26,r27,r28,q2,q3,q4,zero_pow,
        Nat.succ_ne_zero,zero_mul,mul_zero,one_pow,mul_one,one_mul,zero_add,add_zero] at hP1
      linear_combination hP1
    · simp only [Row66.limit,row66P2,Form66.readAtom,Form66.readLit,Form66.readMul,
        Form66.readAdd,Form66.readPow,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,
        r0,r1,r17,r18,r19,r20,r21,r22,r25,r26,r27,r28,q2,q3,q4,zero_pow,
        Nat.succ_ne_zero,zero_mul,mul_zero,one_pow,mul_one,one_mul,zero_add,add_zero] at hP2
      linear_combination hP2
    · simp only [Row66.limit,row66P3,Form66.readAtom,Form66.readLit,Form66.readMul,
        Form66.readAdd,Form66.readPow,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,
        r0,r1,r17,r18,r19,r20,r21,r22,r25,r26,r27,r28,q2,q3,q4,zero_pow,
        Nat.succ_ne_zero,zero_mul,mul_zero,one_pow,mul_one,one_mul,zero_add,add_zero] at hP3
      linear_combination hP3
    · simp only [Row66.limit,row66H0,Form66.readAtom,Form66.readLit,Form66.readMul,
        Form66.readAdd,Form66.readPow,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,
        r0,r1,r17,r18,r19,r20,r21,r22,r25,r26,r27,r28,q2,q3,q4,zero_pow,
        Nat.succ_ne_zero,zero_mul,mul_zero,one_pow,mul_one,one_mul,zero_add,add_zero] at hH0
      linear_combination (ρ 24) * hH0 + (2*y 1 - 30*y 9) * q2
    · simp only [Row66.limit,row66H1,Form66.readAtom,Form66.readLit,Form66.readMul,
        Form66.readAdd,Form66.readPow,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,
        r0,r1,r17,r18,r19,r20,r21,r22,r25,r26,r27,r28,q2,q3,q4,zero_pow,
        Nat.succ_ne_zero,zero_mul,mul_zero,one_pow,mul_one,one_mul,zero_add,add_zero] at hH1
      linear_combination (ρ 24) * hH1 + (4*y 3 - 36*y 9) * q2
    · simp only [Row66.limit,row66H2,Form66.readAtom,Form66.readLit,Form66.readMul,
        Form66.readAdd,Form66.readPow,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,
        r0,r1,r17,r18,r19,r20,r21,r22,r25,r26,r27,r28,q2,q3,q4,zero_pow,
        Nat.succ_ne_zero,zero_mul,mul_zero,one_pow,mul_one,one_mul,zero_add,add_zero] at hH2
      linear_combination (ρ 24) * hH2 + (6*y 5) * q2
    · simp only [Row66.limit,row66G0,Form66.readAtom,Form66.readLit,Form66.readMul,
        Form66.readAdd,Form66.readPow,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,
        r0,r1,r17,r18,r19,r20,r21,r22,r25,r26,r27,r28,q2,q3,q4,zero_pow,
        Nat.succ_ne_zero,zero_mul,mul_zero,one_pow,mul_one,one_mul,zero_add,add_zero] at hG0
      apply mul_left_cancel₀ nz
      rw [mul_zero]
      linear_combination hG0
    · simp only [Row66.limit,row66B0,Form66.readAtom,Form66.readLit,Form66.readMul,
        Form66.readAdd,Form66.readPow,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,
        r0,r1,r17,r18,r19,r20,r21,r22,r25,r26,r27,r28,q2,q3,q4,zero_pow,
        Nat.succ_ne_zero,zero_mul,mul_zero,one_pow,mul_one,one_mul,zero_add,add_zero] at hB0
      linear_combination hB0
    · simp only [Row66.limit,row66B1,Form66.readAtom,Form66.readLit,Form66.readMul,
        Form66.readAdd,Form66.readPow,Int.cast_ofNat,Int.cast_neg,Int.cast_one,Int.cast_zero,
        r0,r1,r17,r18,r19,r20,r21,r22,r25,r26,r27,r28,q2,q3,q4,zero_pow,
        Nat.succ_ne_zero,zero_mul,mul_zero,one_pow,mul_one,one_mul,zero_add,add_zero] at hB1
      linear_combination hB1
  have z := linear66_zero nz lin
  intro i
  have u := z i
  fin_cases i
  · exact u
  · exact u
  · exact (mul_eq_zero.mp (show ρ 24 * y 2 = 0 from u)).resolve_left qn
  · exact u
  · exact (mul_eq_zero.mp (show ρ 24 * y 4 = 0 from u)).resolve_left qn
  · exact u
  · exact (mul_eq_zero.mp (show ρ 24 * y 6 = 0 from u)).resolve_left qn
  · exact u
  · exact (mul_eq_zero.mp (show ρ 24 * y 8 = 0 from u)).resolve_left qn
  · exact u

end QSR.Integration.Ord.AxisField.Fast
