import ComputeGBJ
import ComputeBBJ
import ComputeCBJ
import ComputeFBJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB


variable {F : Type} [_root_.Field F] [CharZero F] {v : ℕ → F}

theorem readFaceBM {p a b : Form65} {w : ℕ → Form65}
    (sq : v 0^2= -1) (h : p.eval v=0) (e : (fun j => (w j).eval v)=v)
    (c : exactBF (subHW1j (mapForm w p) (.mul a b))=true) (na : a.eval v≠0) :
    b.eval v=0 := by
  have eq := evalEq sq c
  rw [evalSubst,e,h,mul_evalBB] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left na

theorem initialBJ (sq : v 0^2= -1) (ni : v 0≠0) (na : v 2≠0) (nt : v 14≠0)
    (r0 : v 13=0) (s0 : v 18=0) (g : bodyG.eval v=0) (b : bodyB.eval v=0)
    (c : bodyC.eval v=0) (f : bodyF.eval v=0) :
    v 10=4*(v 9*v 14) ∧ v 11= -16*(v 9*v 14) ∧ v 12=2*(v 9*v 14) := by
  have e : (fun j => (first j).eval v)=v := by
    funext j
    unfold first
    split
    · next u =>
      rcases u with rfl|rfl <;> simp only [lit_evalBB,Int.cast_zero,r0,s0]
    · rfl
  have sg := readFaceBM sq g e firstG (by
    simp only [facBJG,mul_evalBB,powHW1j_evalBB,lit_evalBB,atom_evalBB]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 na) (pow_ne_zero 2 nt)))
  have sb := readFaceBM sq b e firstB (by
    simp only [facBJB,mul_evalBB,powHW1j_evalBB,lit_evalBB,atom_evalBB]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 4 na) (pow_ne_zero 4 nt)))
  simp only [faceBJG,faceBJB,add_evalBB,mul_evalBB,lit_evalBB,atom_evalBB,Int.cast_ofNat] at sg sb
  have sx : v 10=2*v 12 := by linear_combination (sb-sg)/3
  have sy : v 11= -8*v 12 := by linear_combination (4*sg-sb)/3
  have m : (fun j => (midway j).eval v)=v := by
    funext j
    unfold midway
    split_ifs with k l
    · subst j
      rw [mul_evalBB,lit_evalBB,Int.cast_ofNat,atom_evalBB,sx]
    · subst j
      rw [mul_evalBB,lit_evalBB,Int.cast_neg,Int.cast_ofNat,atom_evalBB,sy]
    · exact congrFun e j
  have sc := readFaceBM sq c m firstC (by
    simp only [facBJC,mul_evalBB,powHW1j_evalBB,lit_evalBB,atom_evalBB]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 6 na) (pow_ne_zero 6 nt)))
  have sf := readFaceBM sq f m firstF (by
    simp only [facBJF,mul_evalBB,powHW1j_evalBB,lit_evalBB,atom_evalBB]
    exact mul_ne_zero (by norm_num) (mul_ne_zero ni (mul_ne_zero (pow_ne_zero 7 na) (pow_ne_zero 7 nt))))
  simp only [faceBJC,faceBJF,subHW1j_evalBB,mul_evalBB,lit_evalBB,atom_evalBB,Int.cast_ofNat] at sc sf
  have z2 : (2*(v 9*v 14)-v 12)^2=0 := by linear_combination (sf-25*sc)/12
  have z := (sub_eq_zero.mp (pow_eq_zero z2)).symm
  exact ⟨by rw [sx,z];ring,by rw [sy,z];ring,z⟩

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
