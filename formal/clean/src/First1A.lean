import FinalAB
import Header0w
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 640000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Polynomial

theorem factor {F : Type} [_root_.Field F] [CharZero F] (a b l p q r d w : F)
    (p0 : p=2*d-2+b*l/2) (p1 : q=0) (p2 : 2*b*r=a*(b*l-4)) :
    Fast0w.compact a b l p q r w (d*w)=4*a*w*(d-1)^2*(a*b+(4*d-1)*w^2) := by
  rw [p0,p1]
  unfold Fast0w.compact
  linear_combination (3*a*b*w-2*a*b*d*w-3*w^3+d*w^3)*p2

theorem notSecond {F : Type} [_root_.Field F] [Algebra ℂ F] {w : F}
    (t : Transcendental ℂ w) (c d : ℂ) (n : c≠0) :
    algebraMap ℂ F c+algebraMap ℂ F d*w^2≠0 := by
  intro e
  have z : C c+C d*Polynomial.X^2=(0:Polynomial ℂ) :=
    SmallAB.inj t (by simpa using e)
  have r := congrArg (fun p : Polynomial ℂ => p.eval 0) z
  simp at r
  exact n r

theorem parameters (m : Mark Ω B Ψ) (r : Remaining) (u : Required m r) :
    (r.p₂ 0:ℂ)=2*slope m r-2+(m.b:ℂ)*m.lam/2 ∧
    (r.p₂ 1:ℂ)=0 ∧ 2*(m.b:ℂ)*r.p₂ 2=(m.a:ℂ)*((m.b:ℂ)*m.lam-4) := by
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have hi := u.1
  refine ⟨?_,u.2.1,?_⟩
  · unfold SmallAB.slope u2 aux2
    linear_combination -hi/4
  · field_simp at hi
    linear_combination -hi

theorem slopeOne (r : Remaining) (co : ConstantsIn O) {w : ResidueField O} (u : Required m r)
    (tr : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
          Transcendental ℂ w)
    (e : Fast0w.compact (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ))
      (putConstant co (m.lam:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ))
      (putConstant co (r.p₂ 2:ℂ)) w (putConstant co (slope m r)*w)=0) :
    slope m r=1 := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have nb : (m.b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  have nc := notSecond tr ((m.a:ℂ)*m.b) (4*slope m r-1) (mul_ne_zero na nb)
  change putConstant co _+putConstant co _*w^2≠0 at nc
  simp only [map_mul,map_sub,map_one,map_ofNat] at nc
  obtain ⟨e0,e1,e2⟩ := parameters m r u
  have a0 := congrArg (putConstant co) e0
  have a1 := congrArg (putConstant co) e1
  have a2 := congrArg (putConstant co) e2
  simp only [map_mul,map_sub,map_add,map_zero,map_div₀,map_ofNat] at a0 a1 a2
  rw [factor _ _ _ _ _ _ _ _ a0 a1 a2] at e
  have ha : putConstant co (m.a:ℂ)≠0 := by
    exact fun v => na ((putConstant co).injective (v.trans (map_zero _).symm))
  have hw : w≠0 := by
    intro j
    have nt : Transcendental ℂ w := tr
    rw [j] at nt
    exact nt isAlgebraic_zero
  have z := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right nc)).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) ha) hw)
  exact (putConstant co).injective ((sub_eq_zero.mp (by by_contra g;exact pow_ne_zero 2 g z)).trans (map_one _).symm)
end QSR.Integration.Ord.AxisField.Lower.Bounded1
