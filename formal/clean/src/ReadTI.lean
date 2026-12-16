import BasicTI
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
namespace CommonTI
open FaceZ





open Time0s Time0t EndW0r CommonTB
open CommonTF (Clock eps frame_x inputs normX normT term term_spec act coeff mainR mainH)
variable {E x y : K} {d v w a b : ResidueField O}

open FastGe
noncomputable def symbols (p : Panel h O E d) (r : Remaining)
    (χ ι A B C : ResidueField O) (j : ℕ) : ResidueField O :=
  if j=0 then 1 else if j≤16 then putConstant p.co (coeff m r j) else
  if j=27 then χ else if j=29 then ι else if j=30 then putConstant p.co ((m.lam:ℂ)/2)
  else if j=31 then d else if j=32 then A else if j=33 then B else if j=34 then C else 0

theorem symbols_ne (p : Panel h O E d) (r : Remaining)
    (χ ι A B C : ResidueField O) : basis (symbols p r χ ι A B C)≠0 :=
  mul_ne_zero one_ne_zero ((map_ne_zero (putConstant p.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))

noncomputable def feed (j : ℕ) : FastGe.Dual :=
  if j≤1 then .lit 0 else if j≤16 then .ofTerms (.atom j) (.lit 0) else
  if j=18 then .ofTerms (.div (.neg (.lit 1)) (.lit 2)) (.atom 32) else
  if j=19 then .ofTerms (.div (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 32)) else
  if j=20 then .ofTerms (.neg (.lit 1)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 32))) else
  if j=21 then .ofTerms (.lit 3) (.mul (.sub (.lit 1) (.lit 3)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 32)))) else
  if j=22 then .ofTerms (.div (.mul (.mul (.neg (.lit 5)) (.atom 29)) (.atom 27)) (.lit 48)) (.atom 34) else
  if j=23 then .ofTerms (.lit 0) (.sub (.atom 34) (.mul (.mul (.atom 29) (.atom 2)) (.atom 3))) else
  if j=24 then .ofTerms (.lit 0) (.mul (.lit 2) (.mul (.mul (.atom 29) (.atom 2)) (.atom 3))) else
  if j=25 then .ofTerms (.lit 0) (.mul (.neg (.lit 8)) (.mul (.mul (.atom 29) (.atom 2)) (.atom 3))) else
  if j=26 then .ofTerms (.lit 0) (.lit 1) else
  if j=27 then .ofTerms (.atom 27) (.atom 33) else
  if j=28 then .ofTerms (.lit 0) (.atom 31) else
  if j=29 then .ofTerms (.atom 29) (.lit 0) else
  if j=30 then .ofTerms (.div (.atom 4) (.lit 2)) (.lit 0) else
  .lit 0

section

open Time0s Time0t EndW0r CommonTB
open CommonTF (Clock eps frame_x inputs normX normT term term_spec act coeff mainR mainH)
variable {E x y : K} {d v w a b : ResidueField O}


open FastGe
variable {p : Panel h O E d} {i : ℂ} {r : Remaining} {χ ι A B C : ResidueField O}

noncomputable def rateR : Term55 := (.div (.neg (.sub (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul (.mul (.mul (.mul (.lit 1920) (.atom 32)) (.pow (.atom 29) 2)) (.atom 2)) (.atom 27)) (.mul (.mul (.mul (.lit 2304) (.atom 32)) (.atom 2)) (.atom 27))) (.mul (.mul (.mul (.mul (.lit 192) (.atom 33)) (.atom 2)) (.atom 3)) (.atom 4))) (.mul (.mul (.mul (.lit 768) (.atom 33)) (.atom 2)) (.atom 6))) (.mul (.mul (.lit 1536) (.atom 33)) (.atom 2))) (.mul (.mul (.mul (.lit 384) (.atom 33)) (.atom 3)) (.atom 8))) (.mul (.mul (.mul (.lit 6912) (.atom 34)) (.atom 29)) (.atom 2))) (.mul (.mul (.mul (.lit 2304) (.pow (.atom 29) 2)) (.pow (.atom 2) 2)) (.atom 3))) (.mul (.mul (.mul (.lit 25) (.pow (.atom 29) 2)) (.atom 2)) (.pow (.atom 27) 2))) (.mul (.mul (.mul (.lit 3456) (.atom 29)) (.atom 2)) (.atom 7))) (.mul (.mul (.lit 2304) (.pow (.atom 2) 2)) (.atom 3))) (.mul (.mul (.mul (.mul (.lit 1152) (.atom 2)) (.atom 3)) (.atom 27)) (.atom 7))) (.mul (.mul (.lit 576) (.atom 2)) (.pow (.atom 4) 2)))) (.lit 192))

theorem readR_ok : zeroCheck ((runCode rateR).plus
    (FastGe.Dual.expand feed mainR).rate.neg)=true := by decide +kernel

theorem readR (r : Remaining)
    (ok : ∀ j, Tracks p (symbols p r χ ι A B C) (inputs h r i j) (feed j))
    (eq : mainR.read (inputs h r i)=0) :
    ((-((((((((((((((((1920 * A) * (ι ^ 2)) * (putConstant p.co ((m.a):ℂ))) * χ) - (((2304 * A) * (putConstant p.co ((m.a):ℂ))) * χ)) - ((((192 * B) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((m.b):ℂ))) * (putConstant p.co ((m.lam):ℂ)))) + (((768 * B) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((r.p₂ 0):ℂ)))) + ((1536 * B) * (putConstant p.co ((m.a):ℂ)))) - (((384 * B) * (putConstant p.co ((m.b):ℂ))) * (putConstant p.co ((r.p₂ 2):ℂ)))) + (((6912 * C) * ι) * (putConstant p.co ((m.a):ℂ)))) - (((2304 * (ι ^ 2)) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (putConstant p.co ((m.b):ℂ)))) + (((25 * (ι ^ 2)) * (putConstant p.co ((m.a):ℂ))) * (χ ^ 2))) + (((3456 * ι) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((r.p₂ 1):ℂ)))) - ((2304 * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (putConstant p.co ((m.b):ℂ)))) + ((((1152 * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((m.b):ℂ))) * χ) * (putConstant p.co ((r.p₂ 1):ℂ)))) - ((576 * (putConstant p.co ((m.a):ℂ))) * ((putConstant p.co ((m.lam):ℂ)) ^ 2)))) / 192)=0 := by
  have z := Tracks.infer (symbols_ne p r χ ι A B C)
    (Tracks.eval _ feed ok mainR) eq rateR readR_ok
  change ((-((((((((((((((((((1920:ℕ):ResidueField O) * A) * (ι ^ 2)) * (putConstant p.co ((m.a):ℂ))) * χ) - (((((2304:ℕ):ResidueField O) * A) * (putConstant p.co ((m.a):ℂ))) * χ)) - ((((((192:ℕ):ResidueField O) * B) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((m.b):ℂ))) * (putConstant p.co ((m.lam):ℂ)))) + (((((768:ℕ):ResidueField O) * B) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((r.p₂ 0):ℂ)))) + ((((1536:ℕ):ResidueField O) * B) * (putConstant p.co ((m.a):ℂ)))) - (((((384:ℕ):ResidueField O) * B) * (putConstant p.co ((m.b):ℂ))) * (putConstant p.co ((r.p₂ 2):ℂ)))) + (((((6912:ℕ):ResidueField O) * C) * ι) * (putConstant p.co ((m.a):ℂ)))) - (((((2304:ℕ):ResidueField O) * (ι ^ 2)) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (putConstant p.co ((m.b):ℂ)))) + (((((25:ℕ):ResidueField O) * (ι ^ 2)) * (putConstant p.co ((m.a):ℂ))) * (χ ^ 2))) + (((((3456:ℕ):ResidueField O) * ι) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((r.p₂ 1):ℂ)))) - ((((2304:ℕ):ResidueField O) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (putConstant p.co ((m.b):ℂ)))) + ((((((1152:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((m.b):ℂ))) * χ) * (putConstant p.co ((r.p₂ 1):ℂ)))) - ((((576:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * ((putConstant p.co ((m.lam):ℂ)) ^ 2)))) / ((192:ℕ):ResidueField O))=0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_one] using z

noncomputable def rateH : Term55 := (.div (.neg (.sub (.add (.add (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.add (.add (.sub (.sub (.add (.sub (.sub (.mul (.mul (.mul (.mul (.lit 33984) (.atom 32)) (.atom 29)) (.pow (.atom 2) 2)) (.atom 27)) (.mul (.mul (.mul (.lit 17280) (.atom 33)) (.atom 29)) (.pow (.atom 2) 2))) (.mul (.mul (.lit 182016) (.atom 34)) (.pow (.atom 2) 2))) (.mul (.mul (.mul (.lit 325) (.pow (.atom 29) 3)) (.pow (.atom 2) 2)) (.pow (.atom 27) 2))) (.mul (.mul (.mul (.mul (.lit 720) (.pow (.atom 29) 2)) (.pow (.atom 2) 2)) (.atom 27)) (.atom 4))) (.mul (.mul (.mul (.mul (.lit 1440) (.pow (.atom 29) 2)) (.atom 2)) (.atom 27)) (.atom 8))) (.mul (.mul (.mul (.lit 1200) (.atom 29)) (.pow (.atom 2) 2)) (.pow (.atom 27) 2))) (.mul (.mul (.mul (.lit 6336) (.atom 29)) (.pow (.atom 2) 2)) (.pow (.atom 4) 2))) (.mul (.mul (.mul (.lit 192) (.atom 5)) (.pow (.atom 2) 2)) (.atom 27))) (.mul (.mul (.mul (.mul (.lit 384) (.pow (.atom 2) 2)) (.atom 3)) (.atom 27)) (.pow (.atom 4) 2))) (.mul (.mul (.mul (.mul (.lit 1920) (.pow (.atom 2) 2)) (.atom 27)) (.atom 4)) (.atom 6))) (.mul (.mul (.mul (.lit 1344) (.pow (.atom 2) 2)) (.atom 27)) (.atom 4))) (.mul (.mul (.lit 38016) (.pow (.atom 2) 2)) (.atom 7))) (.mul (.mul (.mul (.mul (.mul (.lit 768) (.atom 2)) (.atom 3)) (.atom 27)) (.atom 4)) (.atom 8))) (.mul (.mul (.mul (.lit 1536) (.atom 2)) (.atom 27)) (.atom 14))) (.mul (.mul (.mul (.lit 6144) (.atom 2)) (.atom 27)) (.atom 11))) (.mul (.mul (.mul (.mul (.lit 2304) (.atom 2)) (.atom 27)) (.atom 6)) (.atom 8))) (.mul (.mul (.mul (.lit 192) (.atom 2)) (.atom 27)) (.pow (.atom 7) 2))) (.mul (.mul (.mul (.lit 4608) (.atom 2)) (.atom 27)) (.atom 8))) (.mul (.mul (.mul (.lit 1536) (.atom 3)) (.atom 27)) (.pow (.atom 8) 2)))) (.lit 64))

theorem readH_ok : zeroCheck ((runCode rateH).plus
    (FastGe.Dual.expand feed mainH).rate.neg)=true := by decide +kernel

theorem readH (r : Remaining)
    (ok : ∀ j, Tracks p (symbols p r χ ι A B C) (inputs h r i j) (feed j))
    (eq : mainH.read (inputs h r i)=0) :
    ((-(((((((((((((((((((((((33984 * A) * ι) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ) - (((17280 * B) * ι) * ((putConstant p.co ((m.a):ℂ)) ^ 2))) - ((182016 * C) * ((putConstant p.co ((m.a):ℂ)) ^ 2))) + (((325 * (ι ^ 3)) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (χ ^ 2))) - ((((720 * (ι ^ 2)) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ) * (putConstant p.co ((m.lam):ℂ)))) - ((((1440 * (ι ^ 2)) * (putConstant p.co ((m.a):ℂ))) * χ) * (putConstant p.co ((r.p₂ 2):ℂ)))) + (((1200 * ι) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (χ ^ 2))) + (((6336 * ι) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * ((putConstant p.co ((m.lam):ℂ)) ^ 2))) + (((192 * (putConstant p.co ((r.K₀):ℂ))) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ)) + ((((384 * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (putConstant p.co ((m.b):ℂ))) * χ) * ((putConstant p.co ((m.lam):ℂ)) ^ 2))) - ((((1920 * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ) * (putConstant p.co ((m.lam):ℂ))) * (putConstant p.co ((r.p₂ 0):ℂ)))) - (((1344 * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ) * (putConstant p.co ((m.lam):ℂ)))) + ((38016 * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (putConstant p.co ((r.p₂ 1):ℂ)))) + (((((768 * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((m.b):ℂ))) * χ) * (putConstant p.co ((m.lam):ℂ))) * (putConstant p.co ((r.p₂ 2):ℂ)))) - (((1536 * (putConstant p.co ((m.a):ℂ))) * χ) * (putConstant p.co ((r.f₃ 2):ℂ)))) + (((6144 * (putConstant p.co ((m.a):ℂ))) * χ) * (putConstant p.co ((r.m₂ 2):ℂ)))) + ((((2304 * (putConstant p.co ((m.a):ℂ))) * χ) * (putConstant p.co ((r.p₂ 0):ℂ))) * (putConstant p.co ((r.p₂ 2):ℂ)))) + (((192 * (putConstant p.co ((m.a):ℂ))) * χ) * ((putConstant p.co ((r.p₂ 1):ℂ)) ^ 2))) + (((4608 * (putConstant p.co ((m.a):ℂ))) * χ) * (putConstant p.co ((r.p₂ 2):ℂ)))) - (((1536 * (putConstant p.co ((m.b):ℂ))) * χ) * ((putConstant p.co ((r.p₂ 2):ℂ)) ^ 2)))) / 64)=0 := by
  have z := Tracks.infer (symbols_ne p r χ ι A B C)
    (Tracks.eval _ feed ok mainH) eq rateH readH_ok
  change ((-(((((((((((((((((((((((((33984:ℕ):ResidueField O) * A) * ι) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ) - (((((17280:ℕ):ResidueField O) * B) * ι) * ((putConstant p.co ((m.a):ℂ)) ^ 2))) - ((((182016:ℕ):ResidueField O) * C) * ((putConstant p.co ((m.a):ℂ)) ^ 2))) + (((((325:ℕ):ResidueField O) * (ι ^ 3)) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (χ ^ 2))) - ((((((720:ℕ):ResidueField O) * (ι ^ 2)) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ) * (putConstant p.co ((m.lam):ℂ)))) - ((((((1440:ℕ):ResidueField O) * (ι ^ 2)) * (putConstant p.co ((m.a):ℂ))) * χ) * (putConstant p.co ((r.p₂ 2):ℂ)))) + (((((1200:ℕ):ResidueField O) * ι) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (χ ^ 2))) + (((((6336:ℕ):ResidueField O) * ι) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * ((putConstant p.co ((m.lam):ℂ)) ^ 2))) + (((((192:ℕ):ResidueField O) * (putConstant p.co ((r.K₀):ℂ))) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ)) + ((((((384:ℕ):ResidueField O) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (putConstant p.co ((m.b):ℂ))) * χ) * ((putConstant p.co ((m.lam):ℂ)) ^ 2))) - ((((((1920:ℕ):ResidueField O) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ) * (putConstant p.co ((m.lam):ℂ))) * (putConstant p.co ((r.p₂ 0):ℂ)))) - (((((1344:ℕ):ResidueField O) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * χ) * (putConstant p.co ((m.lam):ℂ)))) + ((((38016:ℕ):ResidueField O) * ((putConstant p.co ((m.a):ℂ)) ^ 2)) * (putConstant p.co ((r.p₂ 1):ℂ)))) + (((((((768:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * (putConstant p.co ((m.b):ℂ))) * χ) * (putConstant p.co ((m.lam):ℂ))) * (putConstant p.co ((r.p₂ 2):ℂ)))) - (((((1536:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * χ) * (putConstant p.co ((r.f₃ 2):ℂ)))) + (((((6144:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * χ) * (putConstant p.co ((r.m₂ 2):ℂ)))) + ((((((2304:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * χ) * (putConstant p.co ((r.p₂ 0):ℂ))) * (putConstant p.co ((r.p₂ 2):ℂ)))) + (((((192:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * χ) * ((putConstant p.co ((r.p₂ 1):ℂ)) ^ 2))) + (((((4608:ℕ):ResidueField O) * (putConstant p.co ((m.a):ℂ))) * χ) * (putConstant p.co ((r.p₂ 2):ℂ)))) - (((((1536:ℕ):ResidueField O) * (putConstant p.co ((m.b):ℂ))) * χ) * ((putConstant p.co ((r.p₂ 2):ℂ)) ^ 2)))) / ((64:ℕ):ResidueField O))=0 at z
  simpa only [Nat.cast_ofNat,Nat.cast_one] using z

end

end CommonTI
end QSR.Integration.Ord.AxisField.Lower
