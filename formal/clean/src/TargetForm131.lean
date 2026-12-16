import Slots131
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 88000000
set_option maxRecDepth 64000

private theorem eval_add131 (σ : ℕ → K) (r s : Form65) :
    (r.add s).eval σ = r.eval σ + s.eval σ := rfl

private theorem eval_mul131 (σ : ℕ → K) (r s : Form65) :
    (r.mul s).eval σ = r.eval σ * s.eval σ := rfl

private theorem eval_atom131 (σ : ℕ → K) (j : ℕ) :
    (Form65.atom j).eval σ = σ j := rfl

private theorem eval_lit131 (σ : ℕ → K) (i : ℤ) :
    (Form65.lit i).eval σ = (i:K) := rfl

private theorem clear131 (g x y z Z A d c : K) (yz : y*z=1) (iz : 1/Z=A*d) :
    g^2 * defect129 g Z (test126 g x y z) x z c =
    g^2 * (z*(11+32*x+g*(19*x+30*x^2-13*z)-c*g*(A*d)-g^2*tail128 x z)+x*(1+2*x)) := by
  unfold defect129 test126 cubic126 adjust126
  rw [div_eq_mul_one_div,iz]
  linear_combination g^2*x*(1+2*x)*yz

theorem target_form131 (I g a b lam p₅ p₆ p₇ p₈ A d w x z v u f l y Z : K)
    (yz : y*z=1) (iz : 1/Z=A*d) :
    let σ := slots131 I g a b lam p₅ p₆ p₇ p₈ A d w x z v u f l
    targetH131.eval σ = g^2 * defect129 g Z (test126 g x y z) x z
      (coefficient129 A w x z I a b lam p₅ p₆ p₇ p₈) := by
  intro σ
  rw [clear131 g x y z Z A d _ yz iz]
  simp only [targetH131,eval_add131,eval_mul131,eval_atom131,eval_lit131,
    Int.cast_neg,Int.cast_ofNat,Int.cast_one]
  simp only [show σ 0 = I from rfl,show σ 1 = g from rfl,show σ 2 = a from rfl,
    show σ 3 = b from rfl,show σ 4 = lam from rfl,show σ 5 = p₅ from rfl,
    show σ 6 = p₆ from rfl,show σ 7 = p₇ from rfl,show σ 8 = p₈ from rfl,
    show σ 9 = A from rfl,show σ 10 = d from rfl,show σ 11 = w from rfl,
    show σ 12 = x from rfl,show σ 13 = z from rfl]
  unfold coefficient129 tail128
  ring

end QSR.Integration.Ord.AxisField.Lower
