import Thin101
import Check101H
import Check101G
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 64000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


/-- Changing the representatives of H,G before weighting preserves their
values on the genuine input, including the use of the derivative of P. -/
theorem raw101 (rows : FieldRows h r) :
    read55 h r raw101H = 0 ∧ read55 h r raw101G = 0 := by
  obtain ⟨p,q,s⟩ := rows84 h r rows
  have mul (x y : Term55) : read55 h r (.mul x y) = read55 h r x * read55 h r y := rfl
  have sub (x y : Term55) : read55 h r (.sub x y) = read55 h r x - read55 h r y := rfl
  have dp : read55 h r P81.der = 0 := by
    change δ (read55 h r P81) = 0
    rw [p,map_zero]
  constructor
  · rw [raw101H,sub,q,mul,p,mul_zero,sub_zero]
  · rw [raw101G,sub,sub,sub,s,mul,dp,mul_zero,sub_zero,mul,q,mul_zero,sub_zero,
      mul,p,mul_zero,sub_zero]

theorem thin_rows101 (rows : FieldRows h r) {w v b d : ResidueField O}
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η / (k h)⁻¹^2) 0)
    (size : Size94 h r O η) {i : ℂ} (chart : Chart95 h r O co v η i b d) :
    Thin101 h r O η 2 (.add face97H diffH101) ∧
    Thin101 h r O η 3 (.add face97G diffG101) := by
  have ctxt := chart
  obtain ⟨_,_,nb,_,_,hb,_⟩ := ctxt
  have slots := slots81 h r co st g hw hu nx hb nb
  have small (n : ℕ) (x : Term55) (c : check81 2 n (runCode x) = true) :
      Reduces O ((k h)⁻¹^2*η^n*read55 h r x) 0 :=
    low81 h r co st sm slots 2 n x c
  obtain ⟨zeroH,zeroG⟩ := raw101 h r rows
  have lh := low81 h r co st sm slots 6 1 (.sub (.sub raw101H (.add face97H diffH101)) rest101H) test101H
  have lg := low81 h r co st sm slots 6 2 (.sub (.sub raw101G (.add face97G diffG101)) rest101G) test101G
  constructor
  · apply thin_top101 h r 1 raw101H (.add face97H diffH101) rest101H size lh zeroH
    exact (thin_add101 h r
        (thin_add101 h r
        (thin_mul101 h r 2 0 0 false part101H0 (by decide) (small _ _ test101H0) (pairs97 h r chart _ _ _))
        (thin_add101 h r
        (thin_mul101 h r 2 0 1 false part101H1 (by decide) (small _ _ test101H1) (pairs97 h r chart _ _ _))
        (thin_mul101 h r 2 0 2 false part101H2 (by decide) (small _ _ test101H2) (pairs97 h r chart _ _ _))))
        (thin_add101 h r
        (thin_mul101 h r 2 1 1 false part101H3 (by decide) (small _ _ test101H3) (pairs97 h r chart _ _ _))
        (thin_add101 h r
        (thin_mul101 h r 2 0 1 true part101H4 (by decide) (small _ _ test101H4) (pairs97 h r chart _ _ _))
        (thin_mul101 h r 2 0 2 true part101H5 (by decide) (small _ _ test101H5) (pairs97 h r chart _ _ _)))))
  · apply thin_top101 h r 2 raw101G (.add face97G diffG101) rest101G size lg zeroG
    exact (thin_add101 h r
        (thin_add101 h r
        (thin_add101 h r
        (thin_mul101 h r 3 0 0 false part101G0 (by decide) (small _ _ test101G0) (pairs97 h r chart _ _ _))
        (thin_mul101 h r 3 0 1 false part101G1 (by decide) (small _ _ test101G1) (pairs97 h r chart _ _ _)))
        (thin_add101 h r
        (thin_mul101 h r 3 0 2 false part101G2 (by decide) (small _ _ test101G2) (pairs97 h r chart _ _ _))
        (thin_add101 h r
        (thin_mul101 h r 3 0 3 false part101G3 (by decide) (small _ _ test101G3) (pairs97 h r chart _ _ _))
        (thin_mul101 h r 3 1 1 false part101G4 (by decide) (small _ _ test101G4) (pairs97 h r chart _ _ _)))))
        (thin_add101 h r
        (thin_add101 h r
        (thin_mul101 h r 3 1 2 false part101G5 (by decide) (small _ _ test101G5) (pairs97 h r chart _ _ _))
        (thin_mul101 h r 3 0 1 true part101G6 (by decide) (small _ _ test101G6) (pairs97 h r chart _ _ _)))
        (thin_add101 h r
        (thin_mul101 h r 3 0 2 true part101G7 (by decide) (small _ _ test101G7) (pairs97 h r chart _ _ _))
        (thin_add101 h r
        (thin_mul101 h r 3 0 3 true part101G8 (by decide) (small _ _ test101G8) (pairs97 h r chart _ _ _))
        (thin_mul101 h r 3 1 2 true part101G9 (by decide) (small _ _ test101G9) (pairs97 h r chart _ _ _))))))

end QSR.Integration.Ord.AxisField.Lower

