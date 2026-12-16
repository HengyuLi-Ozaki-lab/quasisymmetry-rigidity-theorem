import RateMoneyAR
import RateSlopeAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.JointAR
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL RawAP


theorem constants (co : ConstantsIn O) (dw : Pair74 h O η 1 w 0)
    (a b s lam k r6 r7 r8 : ℂ) :
    let α := putConstant co a
    let β := putConstant co b
    let σ := putConstant co s
    let l := putConstant co lam
    let p6 := putConstant co r6
    let p7 := putConstant co r7
    let p8 := putConstant co r8
    Pair74 h O η 1 (α*(putConstant co k-4*l)/σ) 0 ∧
      Pair74 h O η 1 (α*l/σ) 0 ∧
      Pair74 h O η 1 (α*β) 0 ∧
      Pair74 h O η 1 (RawAP.constC α β l p6 p7 p8 w) 0 ∧
      Pair74 h O η 1 (RawAP.constD α β σ l p6 p7 p8 w) 0 := by
  let c := fun x : ℂ => Pair74.cst (h:=h) (η:=η) co x
  have f {a b d : ResidueField O} (ha : Pair74 h O η 1 a 0)
      (hb : Pair74 h O η 1 b 0) (hd : Pair74 h O η 1 d 0) : Pair74 h O η 1 (a+b*w^2+d*w) 0 := by
    have w₂ : Pair74 h O η 1 (w^2) 0 := by rw [sq];exact dw.fixed dw
    simpa only [add_zero] using (ha.add (hb.fixed w₂)).add (hd.fixed dw)
  intro α β σ l p6 p7 p8
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [map_div₀,map_mul,map_sub,map_ofNat] using c (a*(k-4*lam)/s)
  · simpa only [map_div₀,map_mul] using c (a*lam/s)
  · simpa only [map_mul] using c (a*b)
  · convert f (c (a*b*(b*lam+2*r6-9)-4*b^2*r8)) (c (b*lam-4*r6+2*b*r8/a)) (c (-6*b*r7)) using 1
    dsimp only [α,β,l,p6,p7,p8,RawAP.constC]
    simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_div₀]
    ring
  · have val := (c (2*s*(b*lam-4*r6+2*b*r8/a))).add ((c (6*s*r7/a-2*lam^2)).fixed dw)
    simpa only [α,β,σ,l,p6,p7,p8,RawAP.constD,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_div₀,add_zero] using val

end QSR.Integration.Ord.AxisField.Lower.JointAR
