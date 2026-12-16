import Source0ak

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Four0ak
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah Double0aj
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}
noncomputable def z0 : Term55 := (.atom 41)
noncomputable def w0 : Term55 := (.atom 1)
noncomputable def x0 : Term55 := .div (.add (.add (.add (.atom 42) (.atom 52)) z0) w0) (.lit 2)
noncomputable def t0 : Term55 := .div (.sub (.add (.sub (.atom 52) (.atom 42)) z0) w0) (.lit 2)
noncomputable def z1 : Term55 := (.add (.mul (.sub (.mul (.sub w0 z0) (.atom 52)) (.mul z0 z0)) (.lit 1)) (.neg (.mul (.atom 2) (.atom 3))))
noncomputable def w1 : Term55 := (.add (.mul (.sub (.mul (.sub z0 w0) (.atom 42)) (.mul w0 w0)) (.lit 1)) (.neg (.mul (.atom 2) (.atom 3))))
noncomputable def x1 : Term55 := .div (.add (.add (.add (.atom 43) (.atom 53)) z1) w1) (.lit 2)
noncomputable def t1 : Term55 := .div (.sub (.add (.sub (.atom 53) (.atom 43)) z1) w1) (.lit 2)
noncomputable def z2 : Term55 := (.add (.mul (.sub (.mul (.sub w0 z0) (.atom 53)) (.mul z0 z1)) (.lit 1)) (.mul (.sub (.mul (.sub w1 z1) (.atom 52)) (.mul z1 z0)) (.lit 1)))
noncomputable def w2 : Term55 := (.add (.mul (.sub (.mul (.sub z0 w0) (.atom 43)) (.mul w0 w1)) (.lit 1)) (.mul (.sub (.mul (.sub z1 w1) (.atom 42)) (.mul w1 w0)) (.lit 1)))
noncomputable def x2 : Term55 := .div (.add (.add (.add (.atom 44) (.atom 54)) z2) w2) (.lit 2)
noncomputable def t2 : Term55 := .div (.sub (.add (.sub (.atom 54) (.atom 44)) z2) w2) (.lit 2)
noncomputable def z3 : Term55 := (.add (.add (.mul (.sub (.mul (.sub w0 z0) (.atom 54)) (.mul z0 z2)) (.lit 1)) (.mul (.sub (.mul (.sub w1 z1) (.atom 53)) (.mul z1 z1)) (.lit 2))) (.mul (.sub (.mul (.sub w2 z2) (.atom 52)) (.mul z2 z0)) (.lit 1)))
noncomputable def w3 : Term55 := (.add (.add (.mul (.sub (.mul (.sub z0 w0) (.atom 44)) (.mul w0 w2)) (.lit 1)) (.mul (.sub (.mul (.sub z1 w1) (.atom 43)) (.mul w1 w1)) (.lit 2))) (.mul (.sub (.mul (.sub z2 w2) (.atom 42)) (.mul w2 w0)) (.lit 1)))
noncomputable def x3 : Term55 := .div (.add (.add (.add (.atom 45) (.atom 55)) z3) w3) (.lit 2)
noncomputable def t3 : Term55 := .div (.sub (.add (.sub (.atom 55) (.atom 45)) z3) w3) (.lit 2)
noncomputable def z4 : Term55 := (.add (.add (.add (.mul (.sub (.mul (.sub w0 z0) (.atom 55)) (.mul z0 z3)) (.lit 1)) (.mul (.sub (.mul (.sub w1 z1) (.atom 54)) (.mul z1 z2)) (.lit 3))) (.mul (.sub (.mul (.sub w2 z2) (.atom 53)) (.mul z2 z1)) (.lit 3))) (.mul (.sub (.mul (.sub w3 z3) (.atom 52)) (.mul z3 z0)) (.lit 1)))
noncomputable def w4 : Term55 := (.add (.add (.add (.mul (.sub (.mul (.sub z0 w0) (.atom 45)) (.mul w0 w3)) (.lit 1)) (.mul (.sub (.mul (.sub z1 w1) (.atom 44)) (.mul w1 w2)) (.lit 3))) (.mul (.sub (.mul (.sub z2 w2) (.atom 43)) (.mul w2 w1)) (.lit 3))) (.mul (.sub (.mul (.sub z3 w3) (.atom 42)) (.mul w3 w0)) (.lit 1)))
noncomputable def x4 : Term55 := .div (.add (.add (.add (.atom 46) (.atom 56)) z4) w4) (.lit 2)
noncomputable def t4 : Term55 := .div (.sub (.add (.sub (.atom 56) (.atom 46)) z4) w4) (.lit 2)
noncomputable def z5 : Term55 := (.add (.add (.add (.add (.mul (.sub (.mul (.sub w0 z0) (.atom 56)) (.mul z0 z4)) (.lit 1)) (.mul (.sub (.mul (.sub w1 z1) (.atom 55)) (.mul z1 z3)) (.lit 4))) (.mul (.sub (.mul (.sub w2 z2) (.atom 54)) (.mul z2 z2)) (.lit 6))) (.mul (.sub (.mul (.sub w3 z3) (.atom 53)) (.mul z3 z1)) (.lit 4))) (.mul (.sub (.mul (.sub w4 z4) (.atom 52)) (.mul z4 z0)) (.lit 1)))
noncomputable def w5 : Term55 := (.add (.add (.add (.add (.mul (.sub (.mul (.sub z0 w0) (.atom 46)) (.mul w0 w4)) (.lit 1)) (.mul (.sub (.mul (.sub z1 w1) (.atom 45)) (.mul w1 w3)) (.lit 4))) (.mul (.sub (.mul (.sub z2 w2) (.atom 44)) (.mul w2 w2)) (.lit 6))) (.mul (.sub (.mul (.sub z3 w3) (.atom 43)) (.mul w3 w1)) (.lit 4))) (.mul (.sub (.mul (.sub z4 w4) (.atom 42)) (.mul w4 w0)) (.lit 1)))
noncomputable def x5 : Term55 := .div (.add (.add (.add (.atom 47) (.atom 57)) z5) w5) (.lit 2)
noncomputable def t5 : Term55 := .div (.sub (.add (.sub (.atom 57) (.atom 47)) z5) w5) (.lit 2)
noncomputable def z6 : Term55 := (.add (.add (.add (.add (.add (.mul (.sub (.mul (.sub w0 z0) (.atom 57)) (.mul z0 z5)) (.lit 1)) (.mul (.sub (.mul (.sub w1 z1) (.atom 56)) (.mul z1 z4)) (.lit 5))) (.mul (.sub (.mul (.sub w2 z2) (.atom 55)) (.mul z2 z3)) (.lit 10))) (.mul (.sub (.mul (.sub w3 z3) (.atom 54)) (.mul z3 z2)) (.lit 10))) (.mul (.sub (.mul (.sub w4 z4) (.atom 53)) (.mul z4 z1)) (.lit 5))) (.mul (.sub (.mul (.sub w5 z5) (.atom 52)) (.mul z5 z0)) (.lit 1)))
noncomputable def w6 : Term55 := (.add (.add (.add (.add (.add (.mul (.sub (.mul (.sub z0 w0) (.atom 47)) (.mul w0 w5)) (.lit 1)) (.mul (.sub (.mul (.sub z1 w1) (.atom 46)) (.mul w1 w4)) (.lit 5))) (.mul (.sub (.mul (.sub z2 w2) (.atom 45)) (.mul w2 w3)) (.lit 10))) (.mul (.sub (.mul (.sub z3 w3) (.atom 44)) (.mul w3 w2)) (.lit 10))) (.mul (.sub (.mul (.sub z4 w4) (.atom 43)) (.mul w4 w1)) (.lit 5))) (.mul (.sub (.mul (.sub z5 w5) (.atom 42)) (.mul w5 w0)) (.lit 1)))
noncomputable def x6 : Term55 := .div (.add (.add (.add (.atom 48) (.atom 58)) z6) w6) (.lit 2)
noncomputable def t6 : Term55 := .div (.sub (.add (.sub (.atom 58) (.atom 48)) z6) w6) (.lit 2)
noncomputable def u0 : Term55 := .div (.sub w0 z0) (.lit 2)
noncomputable def v0 : Term55 := .div (.add z0 w0) (.lit 2)
noncomputable def plug (j : ℕ) : ShearGd.Dual :=
  if j=0 then (Dual.lift (runCode u0)).rotate else
  if j=41 then Dual.lift (runCode v0) else
  if j=42 then Dual.lift (runCode x0) else
  if j=52 then (Dual.lift (runCode t0)).rotate else
  if j=43 then Dual.lift (runCode x1) else
  if j=53 then (Dual.lift (runCode t1)).rotate else
  if j=44 then Dual.lift (runCode x2) else
  if j=54 then (Dual.lift (runCode t2)).rotate else
  if j=45 then Dual.lift (runCode x3) else
  if j=55 then (Dual.lift (runCode t3)).rotate else
  if j=46 then Dual.lift (runCode x4) else
  if j=56 then (Dual.lift (runCode t4)).rotate else
  if j=47 then Dual.lift (runCode x5) else
  if j=57 then (Dual.lift (runCode t5)).rotate else
  if j=48 then Dual.lift (runCode x6) else
  if j=58 then (Dual.lift (runCode t6)).rotate else

  Dual.lift (.atom j)


noncomputable def kernelF := via plug sourceF


end QSR.Integration.Ord.AxisField.Lower.Four0ak
