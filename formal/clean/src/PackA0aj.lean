import Rates0aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}


noncomputable def repAR : Term55 := (.add (.mul (.atom 53) (.mul (.atom 2) (.lit 4))) (.add (.mul (.atom 52) (.add (.mul (.atom 42) (.add (.mul (.atom 41) (.add (.mul (.atom 41) (.mul (.atom 4) (.lit 4))) (.mul (.atom 1) (.mul (.atom 4) (.neg (.lit 8)))))) (.mul (.pow (.atom 1) 2) (.mul (.atom 4) (.lit 4))))) (.add (.mul (.atom 41) (.add (.mul (.atom 1) (.mul (.atom 7) (.neg (.lit 6)))) (.add (.mul (.atom 3) (.add (.mul (.atom 4) (.mul (.atom 2) (.neg (.lit 2)))) (.mul (.atom 8) (.neg (.lit 4))))) (.add (.mul (.atom 6) (.mul (.atom 2) (.lit 8))) (.mul (.atom 2) (.neg (.lit 6))))))) (.mul (.atom 1) (.add (.mul (.atom 1) (.mul (.atom 7) (.lit 6))) (.add (.mul (.atom 3) (.add (.mul (.atom 4) (.mul (.atom 2) (.lit 2))) (.mul (.atom 8) (.lit 4)))) (.add (.mul (.atom 6) (.mul (.atom 2) (.neg (.lit 8)))) (.mul (.atom 2) (.lit 18))))))))) (.add (.mul (.atom 43) (.mul (.atom 2) (.lit 4))) (.add (.mul (.atom 42) (.add (.mul (.atom 41) (.add (.mul (.atom 41) (.mul (.atom 7) (.lit 6))) (.add (.mul (.atom 1) (.mul (.atom 7) (.neg (.lit 6)))) (.add (.mul (.atom 3) (.add (.mul (.atom 4) (.mul (.atom 2) (.lit 2))) (.mul (.atom 8) (.lit 4)))) (.add (.mul (.atom 6) (.mul (.atom 2) (.neg (.lit 8)))) (.mul (.atom 2) (.lit 18))))))) (.mul (.atom 1) (.add (.mul (.atom 3) (.add (.mul (.atom 4) (.mul (.atom 2) (.neg (.lit 2)))) (.mul (.atom 8) (.neg (.lit 4))))) (.add (.mul (.atom 6) (.mul (.atom 2) (.lit 8))) (.mul (.atom 2) (.neg (.lit 6)))))))) (.add (.mul (.atom 41) (.add (.mul (.atom 1) (.add (.mul (.atom 3) (.add (.mul (.atom 4) (.mul (.atom 2) (.lit 2))) (.mul (.atom 8) (.lit 4)))) (.add (.mul (.atom 6) (.mul (.atom 2) (.neg (.lit 8)))) (.mul (.atom 2) (.lit 8))))) (.mul (.atom 3) (.mul (.atom 7) (.mul (.atom 2) (.neg (.lit 6))))))) (.add (.mul (.atom 1) (.mul (.atom 3) (.mul (.atom 7) (.mul (.atom 2) (.neg (.lit 6)))))) (.mul (.atom 3) (.add (.mul (.atom 3) (.add (.mul (.atom 4) (.mul (.pow (.atom 2) 2) (.lit 2))) (.mul (.atom 8) (.mul (.atom 2) (.neg (.lit 8)))))) (.add (.mul (.atom 6) (.mul (.pow (.atom 2) 2) (.lit 4))) (.mul (.pow (.atom 2) 2) (.neg (.lit 16))))))))))))
noncomputable def repAI : Term55 := (.add (.mul (.atom 54) (.mul (.atom 42) (.add (.mul (.atom 41) (.neg (.lit 8))) (.mul (.atom 1) (.lit 8))))) (.add (.mul (.atom 53) (.add (.mul (.atom 52) (.mul (.atom 42) (.add (.mul (.atom 41) (.lit 8)) (.mul (.atom 1) (.neg (.lit 8)))))) (.add (.mul (.atom 43) (.add (.mul (.atom 41) (.neg (.lit 16))) (.mul (.atom 1) (.lit 16)))) (.mul (.atom 42) (.add (.mul (.atom 42) (.add (.mul (.atom 41) (.lit 8)) (.mul (.atom 1) (.neg (.lit 8))))) (.add (.mul (.atom 41) (.mul (.atom 1) (.neg (.lit 4)))) (.mul (.pow (.atom 1) 2) (.lit 4)))))))) (.add (.mul (.atom 52) (.add (.mul (.atom 52) (.add (.mul (.atom 43) (.add (.mul (.atom 41) (.lit 8)) (.mul (.atom 1) (.neg (.lit 8))))) (.mul (.atom 42) (.add (.mul (.atom 41) (.add (.mul (.atom 41) (.lit 4)) (.mul (.atom 1) (.neg (.lit 12))))) (.mul (.pow (.atom 1) 2) (.lit 8)))))) (.add (.mul (.atom 44) (.add (.mul (.atom 41) (.neg (.lit 8))) (.mul (.atom 1) (.lit 8)))) (.add (.mul (.atom 43) (.add (.mul (.atom 42) (.add (.mul (.atom 41) (.lit 8)) (.mul (.atom 1) (.neg (.lit 8))))) (.mul (.atom 41) (.add (.mul (.atom 41) (.neg (.lit 4))) (.mul (.atom 1) (.lit 4)))))) (.add (.mul (.atom 42) (.add (.mul (.atom 42) (.add (.mul (.atom 41) (.add (.mul (.atom 41) (.neg (.lit 8))) (.mul (.atom 1) (.lit 12)))) (.mul (.pow (.atom 1) 2) (.neg (.lit 4))))) (.add (.mul (.atom 41) (.add (.mul (.atom 41) (.add (.mul (.atom 41) (.lit 4)) (.mul (.atom 1) (.neg (.lit 12))))) (.add (.mul (.pow (.atom 1) 2) (.lit 12)) (.mul (.atom 3) (.mul (.atom 2) (.neg (.lit 4))))))) (.mul (.atom 1) (.add (.mul (.pow (.atom 1) 2) (.neg (.lit 4))) (.mul (.atom 3) (.mul (.atom 2) (.lit 4)))))))) (.add (.mul (.atom 41) (.mul (.atom 1) (.pow (.atom 4) 2))) (.mul (.pow (.atom 1) 2) (.mul (.pow (.atom 4) 2) (.neg (.lit 1)))))))))) (.add (.mul (.atom 42) (.mul (.atom 41) (.add (.mul (.atom 41) (.pow (.atom 4) 2)) (.mul (.atom 1) (.mul (.pow (.atom 4) 2) (.neg (.lit 1))))))) (.add (.mul (.atom 41) (.add (.mul (.atom 3) (.mul (.pow (.atom 4) 2) (.atom 2))) (.add (.mul (.atom 4) (.mul (.atom 2) (.neg (.lit 6)))) (.mul (.atom 5) (.mul (.atom 2) (.lit 2)))))) (.mul (.atom 1) (.add (.mul (.atom 3) (.mul (.pow (.atom 4) 2) (.mul (.atom 2) (.neg (.lit 1))))) (.add (.mul (.atom 4) (.mul (.atom 2) (.lit 6))) (.mul (.atom 5) (.mul (.atom 2) (.neg (.lit 2))))))))))))
noncomputable def nullA := headPair repAR repAI
noncomputable def gainA : Term55 := .mul (.lit 2) (.pow (.atom 0) 10)
noncomputable def loadA : Term55 := .mul (.lit 4) (.pow (.atom 2) 0)
noncomputable def leftA := (via site repAR).plus (via site repAI).rotate
noncomputable def rightA := (via translate basicAR).plus (via translate basicAI).rotate
noncomputable def diffA : ShearGd.Dual :=
  (((Dual.lift (runCode gainA)).prod leftA).plus
    ((Dual.lift (runCode loadA)).prod rightA).neg)
theorem rawAR_ok : legal admitted basicAR=true := by decide +kernel
theorem rawAI_ok : legal admitted basicAI=true := by decide +kernel
theorem repAR_ok : legal inside repAR=true := by decide +kernel
theorem repAI_ok : legal inside repAI=true := by decide +kernel
theorem eqA : zeroCheck diffA.re && zeroCheck diffA.im := by decide +kernel

theorem sourceA (r : Remaining) (rows : FieldRows h r) (rot : Rotation h i) :
    Dual.Valid (tag h r i) i 0 nullA := by
  have nz := aux_ne h r i
  have ll := eval_pair nz rot.sq (site_valid h r i) repAR repAI repAR_ok repAI_ok
  have rr := eval_pair nz rot.sq (translate_valid rot r) basicAR basicAI rawAR_ok rawAI_ok
  have or0 := dual_clear (x:=basicAR) (y:=basicAI) (σ:=shifted h r i)
    (basis_ne h r) (checkA r rows rot) reA0 imA0
  rw [or0] at rr
  have dl := (Dual.real i (pval_spec _ nz gainA)).mul rot.sq ll
  have dr := (Dual.real i (pval_spec _ nz loadA)).mul rot.sq rr
  have eq0 := dual_zero (d:=diffA) nz (dl.add dr.neg) eqA
  rw [mul_zero,neg_zero,add_zero] at eq0
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nu : pval (aux h r i) gainA≠0 :=
    mul_ne_zero (show ((2:ℕ):K)≠0 by norm_num) (pow_ne_zero 10 nk)
  have proof := readPair (i:=i) (tag h r i) (tag_ne h r i) repAR repAI
  rw [(mul_eq_zero.mp eq0).resolve_left nu] at proof
  exact proof

end QSR.Integration.Ord.AxisField.Lower.Double0aj
