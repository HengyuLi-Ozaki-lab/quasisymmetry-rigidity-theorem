import Terms68
import Eliminate67

/-! Record a value and its differential as reductions of a common lift.
No derivation on the residue field is required. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

variable {F : Type} [Field F] [Algebra ℂ F]

def DiffPair68 (M : IntermediateField ℂ F) (D : Derivation ℂ F F)
    (O : ValuationSubring F) (v dv : ResidueField O) : Prop :=
  ∃ z ∈ M, Reduces O z v ∧ Reduces O (D z) dv

namespace DiffPair68
variable {M : IntermediateField ℂ F} {D : Derivation ℂ F F} {O : ValuationSubring F}
  {a b u v : ResidueField O}

theorem add (p : DiffPair68 M D O a u) (q : DiffPair68 M D O b v) :
    DiffPair68 M D O (a+b) (u+v) := by
  obtain ⟨x,hx,rx,dx⟩ := p
  obtain ⟨y,hy,ry,dy⟩ := q
  exact ⟨x+y,add_mem hx hy,rx.add ry,by rw [map_add];exact dx.add dy⟩

theorem neg (p : DiffPair68 M D O a u) :
    DiffPair68 M D O (-a) (-u) := by
  obtain ⟨x,hx,rx,dx⟩ := p
  exact ⟨-x,neg_mem hx,rx.neg,by rw [map_neg];exact dx.neg⟩

theorem sub (p : DiffPair68 M D O a u) (q : DiffPair68 M D O b v) :
    DiffPair68 M D O (a-b) (u-v) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact p.add q.neg

theorem mul (p : DiffPair68 M D O a u) (q : DiffPair68 M D O b v) :
    DiffPair68 M D O (a*b) (a*v+b*u) := by
  obtain ⟨x,hx,rx,dx⟩ := p
  obtain ⟨y,hy,ry,dy⟩ := q
  refine ⟨x*y,mul_mem hx hy,rx.mul ry,?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact (rx.mul dy).add (ry.mul dx)

theorem square (p : DiffPair68 M D O a u) :
    DiffPair68 M D O (a^2) (a*u+a*u) := by
  rw [pow_two]
  exact p.mul p

theorem cube (p : DiffPair68 M D O a u) :
    DiffPair68 M D O (a^3) (a^2*u+a*(a*u+a*u)) := by
  rw [show a^3 = a^2*a by ring]
  exact p.square.mul p

theorem num (M : IntermediateField ℂ F) (D : Derivation ℂ F F) (O : ValuationSubring F)
    (i : ℕ) : DiffPair68 M D O (i:ResidueField O) 0 := by
  refine ⟨(i:F),M.natCast_mem i,⟨(i:O),map_natCast O.subtype _,map_natCast _ _⟩,?_⟩
  rw [nat_d67]
  exact Reduces.zero O

theorem vanish (p : DiffPair68 M D O a u) (reg : ∀ z ∈ M, D z / z ∈ O)
    (eq : a = 0) : u = 0 := by
  obtain ⟨x,hx,rx,dx⟩ := p
  rw [eq] at rx
  have reg1 (z : F) (hz : z ∈ M) : 1 * D z / z ∈ O := by
    rw [one_mul]; exact reg z hz
  have small := small_der67 reg1 hx rx
  rw [one_mul] at small
  exact dx.unique small

end DiffPair68

end QSR.Integration.Ord.AxisField.Lower
