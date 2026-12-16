import AffineAK
import InterfaceAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}


theorem projection (co : ConstantsIn O) (g : Tangent69 h O η) (nn : n≠0)
    (dn : Pair74 h O η 1 n (n*(2-n))) (dt : Pair74 h O η 1 t (4*t))
    (dw : Pair74 h O η 1 w 0) (dl : Pair74 h O η 1 L₀ (-8*L₀))
    (dj : Pair74 h O η 1 J 0) (dh : Pair74 h O η 1 H 0)
    (pe : Pair74 h O η N R₀ ((n+2)*R₀))
    (pa : Pair74 h O η N A (U+(36*n^3-576*n^2)*C+da n t w L₀ J*R₀))
    (pb : Pair74 h O η N U ((2*n-8)*A+(6-n)*U+(12*n^4+552*n^3-1152*n^2)*C+db n t w L₀ J*R₀))
    (pc : Pair74 h O η N C (3*C*n))
    (l : A*(-8*n^2-96*n+96)+C*(-48*n^5-864*n^4-2304*n^3)+U*(4*n^2+24*n-48)+ob n t w L₀ J H*R₀=0) :
    A=a₁ n t w L₀ J H*R₀ ∧ U=u₁ n t w L₀ J H*R₀ ∧ C=c₁ n t*R₀ := by
  obtain ⟨ha,hb,hc,hz⟩ := affine co nn dn dt dw dl dj dh pe
  suffices A-a₁ n t w L₀ J H*R₀=0 ∧ U-u₁ n t w L₀ J H*R₀=0 ∧ C-c₁ n t*R₀=0 from
    ⟨sub_eq_zero.mp this.1,sub_eq_zero.mp this.2.1,sub_eq_zero.mp this.2.2⟩
  apply determinant g co nn dn (N:=N)
  · convert pa.add (negPair74 ha) using 1 <;> ring
  · convert pb.add (negPair74 hb) using 1 <;> ring
  · convert pc.add (negPair74 hc) using 1 <;> ring
  · linear_combination l - hz

end QSR.Integration.Ord.AxisField.Lower.MixedAK
