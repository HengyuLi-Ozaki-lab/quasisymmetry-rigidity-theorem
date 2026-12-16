import FoldTF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {E s ρ x y : K} {d v w a b : ResidueField O}


open FastGe

noncomputable def coeff (m : Mark Ω B Ψ) (r : Remaining) (j : ℕ) : ℂ :=
  if j=2 then m.a else
  if j=3 then m.b else
  if j=4 then m.lam else
  if j=5 then r.K₀ else
  if j=6 then r.p₂ 0 else
  if j=7 then r.p₂ 1 else
  if j=8 then r.p₂ 2 else
  if j=9 then r.m₂ 0 else
  if j=10 then r.m₂ 1 else
  if j=11 then r.m₂ 2 else
  if j=12 then r.f₃ 0 else
  if j=13 then r.f₃ 1 else
  if j=14 then r.f₃ 2 else
  if j=15 then r.f₃ 3 else
  if j=16 then r.n₂ else
  0

noncomputable def symbols (p : Frame h O E s ρ d) (r : Remaining)
    (χ ι A B C : ResidueField O) (j : ℕ) : ResidueField O :=
  if j=0 then 1 else if j≤16 then putConstant p.co (coeff m r j) else
  if j=27 then χ else if j=29 then ι else if j=30 then putConstant p.co ((m.lam:ℂ)/2)
  else if j=31 then d else if j=32 then A else if j=33 then B else if j=34 then C else 0

theorem symbols_ne (p : Frame h O E s ρ d) (r : Remaining)
    (χ ι A B C : ResidueField O) : basis (symbols p r χ ι A B C)≠0 :=
  mul_ne_zero one_ne_zero ((map_ne_zero (putConstant p.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))

noncomputable def feed (j : ℕ) : FastGe.Dual :=
  if j≤1 then .lit 0 else if j≤16 then .ofTerms (.atom j) (.lit 0) else
  if j=18 then .ofTerms (.div (.neg (.lit 1)) (.lit 2)) (.atom 32) else
  if j=19 then .ofTerms (.div (.lit 1) (.lit 2)) (.mul (.sub (.atom 31) (.lit 1)) (.atom 32)) else
  if j=20 then .ofTerms (.neg (.lit 1)) (.mul (.sub (.atom 31) (.lit 2)) (.mul (.sub (.atom 31) (.lit 1)) (.atom 32))) else
  if j=21 then .ofTerms (.lit 3) (.mul (.sub (.atom 31) (.lit 3)) (.mul (.sub (.atom 31) (.lit 2)) (.mul (.sub (.atom 31) (.lit 1)) (.atom 32)))) else
  if j=22 then .ofTerms (.div (.mul (.mul (.neg (.lit 5)) (.atom 29)) (.atom 27)) (.lit 48)) (.atom 34) else
  if j=23 then .ofTerms (.lit 0) (.mul (.atom 31) (.atom 34)) else
  if j=24 then .ofTerms (.lit 0) (.mul (.sub (.atom 31) (.lit 1)) (.mul (.atom 31) (.atom 34))) else
  if j=25 then .ofTerms (.lit 0) (.mul (.sub (.atom 31) (.lit 2)) (.mul (.sub (.atom 31) (.lit 1)) (.mul (.atom 31) (.atom 34)))) else
  if j=27 then .ofTerms (.atom 27) (.atom 33) else
  if j=29 then .ofTerms (.atom 29) (.lit 0) else
  if j=30 then .ofTerms (.div (.atom 4) (.lit 2)) (.lit 0) else
  .lit 0

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
