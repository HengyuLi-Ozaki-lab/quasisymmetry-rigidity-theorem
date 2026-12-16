import Mask137
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000

variable {O : ValuationSubring K} {σ : ℕ → K} {r : ResidueField O}

private theorem allRed137 {ψ : ℕ → ResidueField O}
    (all : ∀ j, Reduces O (σ j) (ψ j)) (f : Form65) :
    Reduces O (f.eval σ) (f.eval ψ) := by
  induction f with
  | lit z =>
    change Reduces O (z:K) (z:ResidueField O)
    exact ⟨(z:O),map_intCast O.subtype z,map_intCast _ _⟩
  | atom i => exact all i
  | add f g a b => exact a.add b
  | mul f g a b => exact a.mul b

theorem coeff137 (co : ConstantsIn O) (c : Side137 O σ) (rg : Reduces O (σ 1) r)
    (rx : Reduces O (σ 12) (-1/2)) (rv : Reduces O (σ 14) 0) :
    Reduces O (q136.eval σ) 2 ∧ Reduces O ((drive131 1).eval σ) (r*(1+r/2)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  let ψ (j : ℕ) := residue O ⟨_,c.mem j⟩
  have all (j : ℕ) : Reduces O (σ j) (ψ j) := Reduces.self (⟨_,c.mem j⟩ : O)
  have g := (all 1).unique rg
  have x := (all 12).unique rx
  have v := (all 14).unique rv
  have z := (all 13).unique c.sz
  have a := (all 9).unique c.sa
  constructor
  · convert allRed137 all q136 using 1
    simp only [q136,qp136,Form65.eval,g,x,v]
    push_cast
    ring
  · convert allRed137 all (drive131 1) using 1
    simp only [drive131,if_true,Form65.eval,g,x,v,z,a]
    push_cast
    ring

end QSR.Integration.Ord.AxisField.Lower
