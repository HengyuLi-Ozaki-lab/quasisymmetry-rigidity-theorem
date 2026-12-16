import FactsTR
import LawsTQ
import ZeroTL
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CommonBA
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT CommonTR CommonTQ Labels0au
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 20000000
set_option maxRecDepth 50000
attribute [local instance] czW1f
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

variable {F : Type} [_root_.Field F] {σ : ℕ→F}

theorem realVal (φ : ℝ →+* F)
    (h : ∀ i, i<15 ∨ i=16 → σ i∈φ.fieldRange) (p : Term55) (t : plain p=true) :
    ev σ p∈φ.fieldRange := by
  induction p with
  | atom i => exact h i (of_decide_eq_true t)
  | lit n =>
    change (if n=0 then (0:F) else if n=1 then 1 else (n:F))∈φ.fieldRange
    split_ifs
    · exact zero_mem _
    · exact one_mem _
    · exact natCast_mem _ _
  | add a b u v =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp t
    exact add_mem (u ha) (v hb)
  | mul a b u v =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp t
    exact mul_mem (u ha) (v hb)
  | neg a u => exact neg_mem (u t)
  | inv a u => exact inv_mem (u t)
  | der a u => exact False.elim (Bool.false_ne_true t)
  | sub a b u v =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp t
    exact sub_mem (u ha) (v hb)
  | div a b u v =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp t
    exact div_mem (u ha) (v hb)
  | pow a n u => exact pow_mem (u t) n

theorem separate [CharZero F] (φ : ℝ →+* F)
    (h : ∀ i, i<15 ∨ i=16 → σ i∈φ.fieldRange) (sq : (σ 15)^2= -119795/3711)
    (p q : Term55) (hp : plain p=true) (hq : plain q=true)
    (z : ev σ p+σ 15*ev σ q=0) : ev σ p=0 ∧ ev σ q=0 := by
  obtain ⟨x,hx⟩ := realVal φ h p hp
  obtain ⟨y,hy⟩ := realVal φ h q hq
  have e : φ x+σ 15*φ y=0 := by rw [hx,hy]; exact z
  have rx := CommonTL.notImaginary φ x y sq e
  have nz : σ 15≠0 := by
    intro bad
    rw [bad] at sq
    norm_num at sq
  have ep : ev σ p=0 := hx.symm.trans (by rw [rx,map_zero])
  rw [ep,zero_add] at z
  exact ⟨ep,(mul_eq_zero.mp z).resolve_left nz⟩

end QSR.Integration.Ord.AxisField.Lower.CommonBA
