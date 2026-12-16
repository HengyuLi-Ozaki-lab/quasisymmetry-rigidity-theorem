import LinkJ0at
import Shear0at
import Index0at
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Scale0at
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Normal0as
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
variable {s : K} {σ : ℕ→K}
variable {w t : ResidueField O}

theorem all (r : Remaining) (rows : FieldRows h r) (c : Scene h O s w t) :
    Regular O (deriv s) (δ s) ∧ Regular O (deriv s) (W h) ∧ Regular O (deriv s) (torque h) := by
  let x : Fin 3 → K := ![δ s,W h,torque h]
  let y : Fin 3 → ResidueField O := ![1,w,t]
  have mx : ∀ i, x i∈intrinsic h := by
    intro i
    fin_cases i
    · exact intrinsic_stable h _ c.ms
    · have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
      exact l (first_coords h).2.1
    · exact torsion_mem h
  have rx : ∀ i, Reduces O (x i) (y i) := by
    intro i
    fin_cases i
    · exact c.rate0
    · exact c.rw
    · exact c.rt
  have reg : ∀ i, Regular O (deriv s) (x i) := by
    apply Normal0as.regular c.toClock mx rx
    intro j z q p b g
    obtain ⟨v,τ⟩ := indicial r rows c p (g 0) (g 1) (g 2)
    have w := velocity c p (g 0) (g 1) (g 2)
    intro i
    fin_cases i
    · exact v
    · exact w
    · exact τ
  exact ⟨reg 0,reg 1,reg 2⟩

theorem start (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (strong : Time0s.StrongEnd h O) :
    ∃ (s : K) (w t : ResidueField O), Scene h O s w t ∧
      2*w^2+putConstant co ((m.a:ℂ)*(m.b:ℂ))=0 ∧ GainsN1s h O ∧
      Regular O (deriv s) (δ s) ∧ Regular O (deriv s) (W h) ∧ Regular O (deriv s) (torque h) ∧
      pval (grid (symbolW0q h r) s) (assemble rowRParts) = 0 ∧
      pval (grid (symbolW0q h r) s) (assemble rowHParts) = 0 ∧
      pval (grid (symbolW0q h r) s) (assemble rowJParts) = 0 := by
  obtain ⟨s,w,t,c,hp,g⟩ := scene r rows ends co strong
  obtain ⟨v,x,y⟩ := all r rows c
  exact ⟨s,w,t,c,hp,g,v,x,y,realR r rows c.eq,realH r rows c.eq,realJ r rows c.eq⟩

end QSR.Integration.Ord.AxisField.Lower.Scale0at
