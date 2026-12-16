import Results0w

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fast0w
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 240000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}


noncomputable def trialSub : ℕ → Expr68 :=
  let c : Expr68 := .add (.mul (.atom 0) (.atom 1)) (.pow (.atom 6) 2)
  let x : Expr68 := .mul (.atom 7) (.atom 6)
  let d : Expr68 := .mul (.neg (.atom 7)) c
  let e : Expr68 := .mul (.mul (.mul (.lit 2) (.atom 7)) (.atom 6)) c
  let t : Expr68 := .atom 10
  fill (.atom 0) (.atom 1) (.atom 2) (.atom 3) (.lit 0) (.atom 5) (.atom 6) x d e t
    (.mul t x) (.mul t (.add d (.pow x 2)))
    (.mul t (.add (.add e (.mul (.mul (.lit 3) x) d)) (.pow x 3)))

variable {F : Type} [Field F]

noncomputable def trialAt (a b l p r w x t : F) := fill a b l p 0 r w x 0 0 t 0 0 0

theorem trialForm (a b l p r w x t : F) :
    (fun i => (trialSub i).read (trialAt a b l p r w x t)) =
    let y := x*w
    let d := -x*(a*b+w^2)
    let e := 2*x*w*(a*b+w^2)
    fill a b l p 0 r w y d e t (t*y) (t*(d+y^2)) (t*(e+3*y*d+y^3)) := by
  unfold trialSub
  dsimp only
  erw [mapFill (fun m : Expr68 => m.read (trialAt a b l p r w x t))]
  change
    let y := x*w
    let d := -x*(a*b+w^2)
    let e := ((2:ℕ):F)*x*w*(a*b+w^2)
    fill a b l p ((0:ℕ):F) r w y d e t (t*y) (t*(d+y^2)) (t*(e+((3:ℕ):F)*y*d+y^3)) = _
  simp only [Nat.cast_zero,Nat.cast_ofNat]

noncomputable def trialLeft0 : Expr68 := .mul (.lit 2) allCode
noncomputable def trialBase0 : Expr68 := (.mul (.mul (.lit 18) (.atom 6)) (.mul (.pow (.atom 0) 3) (.add (.pow (.atom 6) 2) (.mul (.atom 0) (.atom 1)))))
noncomputable def trialCoeff0_0 : Expr68 := (.add (.add (.add (.add (.add (.add (.mul (.neg (.lit 384)) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3))) (.mul (.mul (.neg (.lit 22208)) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3)))) (.add (.mul (.mul (.neg (.lit 14560)) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3))) (.mul (.mul (.neg (.lit 288)) (.atom 1)) (.mul (.atom 6) (.pow (.atom 0) 4))))) (.add (.add (.mul (.mul (.neg (.lit 288)) (.atom 7)) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3))) (.mul (.mul (.neg (.lit 96)) (.atom 3)) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3)))) (.add (.mul (.mul (.lit 384) (.pow (.atom 0) 3)) (.mul (.pow (.atom 6) 3) (.pow (.atom 7) 2))) (.add (.mul (.mul (.lit 768) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 6) (.pow (.atom 6) 3))) (.mul (.mul (.neg (.lit 69760)) (.atom 7)) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 16896)) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 2) (.mul (.pow (.atom 6) 3) (.pow (.atom 7) 2)))) (.mul (.mul (.neg (.lit 15360)) (.atom 1)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 6))))) (.add (.mul (.mul (.neg (.lit 6144)) (.atom 0)) (.mul (.atom 5) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 5)))) (.mul (.mul (.neg (.lit 960)) (.atom 2)) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))))) (.add (.add (.mul (.mul (.neg (.lit 768)) (.atom 0)) (.mul (.atom 5) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.mul (.mul (.neg (.lit 768)) (.atom 1)) (.mul (.pow (.atom 5) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5))))) (.add (.mul (.mul (.neg (.lit 96)) (.atom 5)) (.mul (.atom 6) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2)))) (.add (.mul (.mul (.lit 24) (.atom 1)) (.mul (.atom 2) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3)))) (.mul (.mul (.lit 24) (.atom 2)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 1) 2))))))))) (.add (.add (.add (.add (.mul (.mul (.lit 48) (.atom 1)) (.mul (.atom 3) (.mul (.atom 6) (.pow (.atom 0) 4)))) (.mul (.mul (.lit 48) (.atom 1)) (.mul (.atom 5) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.lit 3968) (.atom 3)) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.lit 9632) (.atom 7)) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))))) (.add (.add (.mul (.mul (.lit 10592) (.atom 1)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 2)))) (.mul (.mul (.lit 13824) (.atom 2)) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 5))))) (.add (.mul (.mul (.lit 16896) (.atom 3)) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3)))) (.add (.mul (.mul (.lit 43648) (.atom 1)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 4)))) (.mul (.mul (.neg (.lit 13056)) (.mul (.atom 1) (.atom 2))) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 12288)) (.mul (.atom 0) (.atom 5))) (.mul (.atom 7) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 5)))) (.mul (.mul (.neg (.lit 9024)) (.mul (.atom 2) (.pow (.atom 0) 2))) (.mul (.pow (.atom 10) 2) (.mul (.pow (.atom 6) 5) (.pow (.atom 7) 2))))) (.add (.mul (.mul (.neg (.lit 6560)) (.mul (.atom 1) (.atom 2))) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.add (.mul (.mul (.neg (.lit 4672)) (.mul (.atom 1) (.atom 3))) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 2)))) (.mul (.mul (.neg (.lit 3072)) (.mul (.atom 0) (.atom 5))) (.mul (.atom 7) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5))))))) (.add (.add (.mul (.mul (.neg (.lit 3072)) (.mul (.atom 2) (.atom 3))) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.mul (.mul (.neg (.lit 2304)) (.mul (.atom 1) (.atom 5))) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.neg (.lit 2304)) (.mul (.atom 5) (.atom 6))) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 4)))) (.add (.mul (.mul (.neg (.lit 768)) (.mul (.atom 6) (.pow (.atom 0) 2))) (.mul (.pow (.atom 1) 3) (.mul (.pow (.atom 5) 2) (.pow (.atom 10) 2)))) (.mul (.mul (.neg (.lit 96)) (.mul (.atom 6) (.pow (.atom 0) 4))) (.mul (.pow (.atom 1) 3) (.mul (.pow (.atom 2) 2) (.pow (.atom 10) 2)))))))))) (.add (.add (.add (.add (.add (.mul (.mul (.lit 544) (.mul (.atom 2) (.atom 6))) (.mul (.pow (.atom 0) 4) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 2)))) (.mul (.mul (.lit 672) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2))) (.mul (.pow (.atom 2) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.lit 768) (.mul (.atom 1) (.pow (.atom 0) 2))) (.mul (.pow (.atom 2) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.mul (.mul (.lit 1088) (.mul (.atom 1) (.atom 5))) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))))) (.add (.add (.mul (.mul (.lit 1152) (.mul (.atom 2) (.atom 6))) (.mul (.pow (.atom 0) 4) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 4)))) (.mul (.mul (.lit 1536) (.mul (.atom 0) (.atom 3))) (.mul (.atom 5) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5))))) (.add (.mul (.mul (.lit 1536) (.mul (.atom 1) (.atom 3))) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 4)))) (.add (.mul (.mul (.lit 1920) (.mul (.atom 0) (.pow (.atom 1) 2))) (.mul (.pow (.atom 5) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.lit 3456) (.mul (.atom 2) (.pow (.atom 0) 2))) (.mul (.pow (.atom 10) 2) (.mul (.pow (.atom 6) 5) (.pow (.atom 7) 3)))))))) (.add (.add (.add (.mul (.mul (.lit 5120) (.mul (.atom 5) (.atom 6))) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 2)))) (.mul (.mul (.lit 6912) (.mul (.atom 3) (.atom 7))) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.lit 9728) (.mul (.atom 1) (.atom 6))) (.mul (.atom 7) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 4)))) (.mul (.mul (.lit 9984) (.mul (.atom 2) (.pow (.atom 0) 2))) (.mul (.pow (.atom 10) 4) (.mul (.pow (.atom 6) 5) (.pow (.atom 7) 2)))))) (.add (.add (.mul (.mul (.lit 14016) (.mul (.atom 2) (.atom 7))) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.mul (.mul (.lit 14976) (.mul (.atom 2) (.atom 7))) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 5))))) (.add (.mul (.mul (.lit 16256) (.mul (.atom 1) (.atom 6))) (.mul (.atom 7) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 2)))) (.add (.mul (.mul (.neg (.lit 16896)) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 7) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3)))) (.mul (.mul (.neg (.lit 8640)) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 7) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3))))))))) (.add (.add (.add (.add (.mul (.mul (.neg (.lit 3456)) (.mul (.atom 2) (.atom 5))) (.mul (.mul (.pow (.atom 0) 2) (.pow (.atom 1) 2)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.neg (.lit 3072)) (.mul (.atom 5) (.atom 6))) (.mul (.mul (.atom 7) (.pow (.atom 0) 3)) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 4))))) (.add (.mul (.mul (.neg (.lit 1536)) (.mul (.atom 1) (.atom 3))) (.mul (.mul (.atom 5) (.pow (.atom 0) 2)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.neg (.lit 768)) (.mul (.atom 2) (.atom 3))) (.mul (.mul (.atom 7) (.pow (.atom 0) 2)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))))) (.add (.add (.mul (.mul (.neg (.lit 768)) (.mul (.atom 5) (.atom 6))) (.mul (.mul (.atom 7) (.pow (.atom 0) 3)) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 2)))) (.mul (.mul (.neg (.lit 384)) (.mul (.atom 1) (.atom 5))) (.mul (.mul (.atom 7) (.pow (.atom 0) 2)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.neg (.lit 192)) (.mul (.atom 2) (.atom 3))) (.mul (.mul (.atom 6) (.pow (.atom 0) 4)) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 2)))) (.add (.mul (.mul (.lit 192) (.mul (.atom 1) (.atom 7))) (.mul (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 2)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.mul (.mul (.lit 192) (.mul (.atom 7) (.pow (.atom 0) 3))) (.mul (.mul (.pow (.atom 1) 2) (.pow (.atom 2) 2)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))))))) (.add (.add (.add (.mul (.mul (.lit 384) (.mul (.atom 3) (.atom 5))) (.mul (.mul (.atom 6) (.pow (.atom 0) 3)) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 2)))) (.mul (.mul (.lit 576) (.mul (.atom 2) (.atom 5))) (.mul (.mul (.atom 6) (.pow (.atom 0) 3)) (.mul (.pow (.atom 1) 3) (.pow (.atom 10) 2))))) (.add (.mul (.mul (.lit 1152) (.mul (.atom 0) (.atom 1))) (.mul (.mul (.atom 2) (.atom 5)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.add (.mul (.mul (.lit 1920) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 3) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.lit 2304) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.pow (.atom 0) 3) (.pow (.atom 10) 2)) (.mul (.pow (.atom 6) 3) (.pow (.atom 7) 2))))))) (.add (.add (.mul (.mul (.lit 4608) (.mul (.atom 2) (.atom 6))) (.mul (.mul (.atom 7) (.pow (.atom 0) 4)) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 4)))) (.mul (.mul (.lit 12288) (.mul (.atom 1) (.atom 5))) (.mul (.mul (.atom 7) (.pow (.atom 0) 2)) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.mul (.neg (.lit 768)) (.atom 2)) (.mul (.atom 5) (.atom 7))) (.mul (.mul (.pow (.atom 0) 2) (.pow (.atom 1) 2)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.add (.mul (.mul (.mul (.lit 384) (.atom 0)) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 5) (.atom 7)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.mul (.mul (.mul (.lit 384) (.atom 1)) (.mul (.atom 2) (.atom 3))) (.mul (.mul (.atom 7) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))))))))))
noncomputable def trialFactor0_0 : Expr68 := (.add (.neg (.lit 1)) (.atom 7))
noncomputable def trialCoeff0_1 : Expr68 := (.add (.add (.add (.add (.add (.mul (.lit 354) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3))) (.mul (.mul (.neg (.lit 8712)) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.add (.mul (.mul (.neg (.lit 288)) (.atom 2)) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 5))) (.mul (.mul (.neg (.lit 288)) (.pow (.atom 0) 3)) (.mul (.pow (.atom 3) 2) (.pow (.atom 6) 3))))) (.add (.add (.mul (.mul (.neg (.lit 144)) (.atom 1)) (.mul (.pow (.atom 5) 2) (.pow (.atom 6) 5))) (.mul (.mul (.lit 144) (.atom 0)) (.mul (.atom 5) (.pow (.atom 6) 5)))) (.add (.mul (.mul (.lit 1152) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3))) (.add (.mul (.mul (.lit 1176) (.atom 3)) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3))) (.mul (.mul (.lit 2064) (.atom 1)) (.mul (.atom 6) (.pow (.atom 0) 4))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 2304)) (.atom 1)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 4)))) (.mul (.mul (.neg (.lit 2028)) (.atom 1)) (.mul (.atom 3) (.mul (.atom 6) (.pow (.atom 0) 4))))) (.add (.mul (.mul (.neg (.lit 1728)) (.atom 0)) (.mul (.atom 5) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.mul (.mul (.neg (.lit 954)) (.atom 1)) (.mul (.atom 2) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3)))))) (.add (.add (.mul (.mul (.neg (.lit 576)) (.atom 2)) (.mul (.atom 3) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 5)))) (.mul (.mul (.neg (.lit 300)) (.atom 1)) (.mul (.atom 5) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.neg (.lit 90)) (.atom 2)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 1) 2)))) (.add (.mul (.mul (.neg (.lit 48)) (.atom 6)) (.mul (.pow (.atom 0) 4) (.mul (.pow (.atom 1) 3) (.pow (.atom 2) 2)))) (.mul (.mul (.lit 96) (.pow (.atom 0) 3)) (.mul (.pow (.atom 1) 2) (.mul (.pow (.atom 2) 2) (.pow (.atom 6) 3))))))))) (.add (.add (.add (.add (.mul (.mul (.lit 144) (.atom 1)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 3) 2)))) (.mul (.mul (.lit 144) (.atom 1)) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 2) 2) (.pow (.atom 6) 5))))) (.add (.mul (.mul (.lit 288) (.atom 0)) (.mul (.atom 3) (.mul (.atom 5) (.pow (.atom 6) 5)))) (.mul (.mul (.lit 288) (.atom 0)) (.mul (.pow (.atom 1) 2) (.mul (.pow (.atom 5) 2) (.pow (.atom 6) 3)))))) (.add (.add (.mul (.mul (.lit 2112) (.atom 3)) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.lit 2328) (.atom 5)) (.mul (.atom 6) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2))))) (.add (.mul (.mul (.lit 3264) (.atom 2)) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.add (.mul (.mul (.lit 8064) (.atom 1)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 2)))) (.mul (.mul (.neg (.lit 2976)) (.mul (.atom 1) (.atom 2))) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 768)) (.mul (.atom 5) (.atom 6))) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 2)))) (.mul (.mul (.neg (.lit 744)) (.mul (.atom 2) (.atom 5))) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 1) 2) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.neg (.lit 288)) (.mul (.atom 3) (.atom 5))) (.mul (.atom 6) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2)))) (.add (.mul (.mul (.neg (.lit 24)) (.mul (.atom 2) (.atom 3))) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 1) 2)))) (.mul (.mul (.lit 96) (.mul (.atom 1) (.atom 3))) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 2))))))) (.add (.add (.mul (.mul (.lit 192) (.mul (.atom 2) (.atom 5))) (.mul (.atom 6) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 3)))) (.mul (.mul (.lit 216) (.mul (.atom 0) (.atom 1))) (.mul (.atom 2) (.mul (.atom 5) (.pow (.atom 6) 5))))) (.add (.mul (.mul (.lit 552) (.mul (.atom 1) (.atom 2))) (.mul (.atom 3) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3)))) (.add (.mul (.mul (.lit 672) (.mul (.atom 1) (.atom 5))) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.lit 672) (.mul (.atom 2) (.atom 6))) (.mul (.pow (.atom 0) 4) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 2))))))))))
noncomputable def trialFactor0_1 : Expr68 := (.add (.lit 1) (.mul (.lit 4) (.pow (.atom 10) 2)))
noncomputable def trialCoeff0_2 : Expr68 := (.add (.add (.add (.mul (.neg (.lit 354)) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3))) (.mul (.mul (.neg (.lit 72)) (.atom 0)) (.mul (.atom 5) (.pow (.atom 6) 5)))) (.add (.mul (.mul (.lit 72) (.atom 3)) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3))) (.mul (.mul (.lit 144) (.atom 2)) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 5))))) (.add (.add (.mul (.mul (.lit 573) (.atom 1)) (.mul (.atom 6) (.pow (.atom 0) 4))) (.mul (.mul (.neg (.lit 102)) (.atom 1)) (.mul (.atom 2) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.neg (.lit 36)) (.atom 1)) (.mul (.atom 3) (.mul (.atom 6) (.pow (.atom 0) 4)))) (.add (.mul (.mul (.neg (.lit 12)) (.atom 2)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 1) 2)))) (.mul (.mul (.lit 72) (.atom 5)) (.mul (.atom 6) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2))))))))
noncomputable def trialFactor0_2 : Expr68 := (.add (.lit 6) (.add (.mul (.lit 4) (.atom 3)) (.mul (.neg (.lit 2)) (.mul (.atom 1) (.atom 2)))))
noncomputable def trialCoeff0_3 : Expr68 := (.add (.add (.mul (.lit 72) (.mul (.atom 5) (.pow (.atom 6) 5))) (.add (.mul (.lit 390) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 3))) (.mul (.mul (.neg (.lit 1356)) (.atom 1)) (.mul (.atom 6) (.pow (.atom 0) 3))))) (.add (.add (.mul (.mul (.neg (.lit 144)) (.atom 0)) (.mul (.atom 2) (.pow (.atom 6) 5))) (.mul (.mul (.neg (.lit 144)) (.atom 0)) (.mul (.atom 1) (.mul (.atom 5) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.neg (.lit 24)) (.atom 2)) (.mul (.atom 6) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2)))) (.mul (.mul (.lit 300) (.atom 1)) (.mul (.atom 2) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 3)))))))
noncomputable def trialFactor0_3 : Expr68 := (.add (.mul (.neg (.lit 1)) (.mul (.atom 0) (.add (.neg (.lit 4)) (.mul (.atom 1) (.atom 2))))) (.mul (.lit 2) (.mul (.atom 1) (.atom 5))))
noncomputable def trialRight0 : Expr68 :=
  .add trialBase0
    (.add (.add (.mul trialCoeff0_0 trialFactor0_0) (.mul trialCoeff0_1 trialFactor0_1))
      (.add (.mul trialCoeff0_2 trialFactor0_2) (.mul trialCoeff0_3 trialFactor0_3)))

theorem trialCheck0 : equal68 trialSub trialLeft0 trialRight0=true := by decide +kernel

theorem read_trialBase0 [CharZero F] (a b l p r w x t : F) :
    trialBase0.read (trialAt a b l p r w x t) = 2*(9*a^3*w*(a*b+w^2)) := by
  have z : trialBase0.read (trialAt a b l p r w x t) = ((((18:ℕ):F)*w)*((a^3)*((w^2)+(a*b)))) := rfl
  rw [z]
  push_cast
  
  ring

theorem read_trialFactor0_0 [CharZero F] (a b l p r w x t : F) :
    trialFactor0_0.read (trialAt a b l p r w x t) = x-1 := by
  have z : trialFactor0_0.read (trialAt a b l p r w x t) = ((-((1:ℕ):F))+x) := rfl
  rw [z]
  push_cast
  
  ring

theorem read_trialFactor0_1 [CharZero F] (a b l p r w x t : F) :
    trialFactor0_1.read (trialAt a b l p r w x t) = 4*t^2+1 := by
  have z : trialFactor0_1.read (trialAt a b l p r w x t) = (((1:ℕ):F)+(((4:ℕ):F)*(t^2))) := rfl
  rw [z]
  push_cast
  
  ring

theorem read_trialFactor0_2 [CharZero F] (a b l p r w x t : F) :
    trialFactor0_2.read (trialAt a b l p r w x t) = 4*p+6-2*b*l := by
  have z : trialFactor0_2.read (trialAt a b l p r w x t) = (((6:ℕ):F)+((((4:ℕ):F)*p)+((-((2:ℕ):F))*(b*l)))) := rfl
  rw [z]
  push_cast
  
  ring

theorem read_trialFactor0_3 [CharZero F] (a b l p r w x t : F) :
    trialFactor0_3.read (trialAt a b l p r w x t) = 2*b*r-a*(b*l-4) := by
  have z : trialFactor0_3.read (trialAt a b l p r w x t) = (((-((1:ℕ):F))*(a*((-((4:ℕ):F))+(b*l))))+(((2:ℕ):F)*(b*r))) := rfl
  rw [z]
  push_cast
  
  ring

theorem trialNeg [CharZero F] (a b l p q r w x d e t f j o α z : F)
    (_na : a≠0) (_nb : b≠0) (hp : 4*p=12*α-12+8/z+2*b*l-4)
    (hq : q=0) (hr : 2*b*r=a*(b*l-4)) (ht : z*t^2=1)
    (hx : x=α*w) (hd : d= -α*(a*b+w^2)) (he : e=2*α*w*(a*b+w^2))
    (hf : f=t*x) (hj : j=t*(d+x^2)) (ho : o=t*(e+3*x*d+x^3))
    (hz : z= -4) (hα : α=1) :
    allShape a b l p q r w x d e t f j o = 9*a^3*w*(a*b+w^2) := by
  have cα : α-1 = 0 := by rw [hα];norm_num
  have ct : 4*t^2+1 = 0 := by
    rw [hz] at ht
    linear_combination -ht
  have cp : 4*p+6-2*b*l = 0 := by rw [hp,hα,hz];ring
  have cr : 2*b*r-a*(b*l-4)=0 := sub_eq_zero.mpr hr
  let ρ := trialAt a b l p r w α t
  have eq := expr_equal68 (trialAt a b l p r w α t) _ _ _ trialCheck0
  rw [trialForm] at eq
  change ((2:ℕ):F) *
      (let y := α*w
       let dd := -α*(a*b+w^2)
       let ee := 2*α*w*(a*b+w^2)
       allShape a b l p 0 r w y dd ee t (t*y) (t*(dd+y^2)) (t*(ee+3*y*dd+y^3))) =
      trialBase0.read ρ +
        (trialCoeff0_0.read ρ*trialFactor0_0.read ρ + trialCoeff0_1.read ρ*trialFactor0_1.read ρ +
          (trialCoeff0_2.read ρ*trialFactor0_2.read ρ + trialCoeff0_3.read ρ*trialFactor0_3.read ρ)) at eq
  dsimp only [ρ] at eq
  rw [read_trialBase0,read_trialFactor0_0,read_trialFactor0_1,read_trialFactor0_2,read_trialFactor0_3,
    cα,ct,cp,cr] at eq
  simp only [mul_zero,add_zero,Nat.cast_ofNat] at eq
  rw [hf,hj,ho,hq,hx,hd,he]
  exact mul_left_cancel₀ (show (2:F)≠0 by norm_num) eq

noncomputable def trialLeft1 : Expr68 := .mul (.lit 8) allCode
noncomputable def trialBase1 : Expr68 := (.mul (.mul (.lit 90) (.atom 6)) (.mul (.pow (.atom 0) 3) (.add (.mul (.lit 98) (.pow (.atom 6) 2)) (.mul (.lit 71) (.mul (.atom 0) (.atom 1))))))
noncomputable def trialCoeff1_0 : Expr68 := (.add (.add (.add (.add (.add (.add (.mul (.neg (.lit 240)) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3))) (.mul (.mul (.neg (.lit 18616)) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.add (.mul (.mul (.neg (.lit 576)) (.atom 7)) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3))) (.mul (.mul (.neg (.lit 288)) (.atom 1)) (.mul (.atom 6) (.pow (.atom 0) 4))))) (.add (.add (.mul (.mul (.neg (.lit 96)) (.atom 3)) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3))) (.mul (.mul (.lit 384) (.pow (.atom 0) 3)) (.mul (.pow (.atom 6) 3) (.pow (.atom 7) 2)))) (.add (.mul (.mul (.lit 768) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 6) (.pow (.atom 6) 3))) (.add (.mul (.mul (.lit 30112) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3))) (.mul (.mul (.neg (.lit 69760)) (.atom 7)) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 16896)) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 2) (.mul (.pow (.atom 6) 3) (.pow (.atom 7) 2)))) (.mul (.mul (.neg (.lit 15360)) (.atom 1)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 6))))) (.add (.mul (.mul (.neg (.lit 9942)) (.atom 2)) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.mul (.mul (.neg (.lit 1600)) (.atom 1)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 2)))))) (.add (.add (.mul (.mul (.neg (.lit 1216)) (.atom 3)) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.neg (.lit 768)) (.atom 1)) (.mul (.pow (.atom 5) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5))))) (.add (.mul (.mul (.neg (.lit 96)) (.atom 5)) (.mul (.atom 6) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2)))) (.add (.mul (.mul (.lit 24) (.atom 1)) (.mul (.atom 2) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3)))) (.mul (.mul (.lit 24) (.atom 2)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 1) 2))))))))) (.add (.add (.add (.add (.mul (.mul (.lit 48) (.atom 1)) (.mul (.atom 3) (.mul (.atom 6) (.pow (.atom 0) 4)))) (.mul (.mul (.lit 48) (.atom 1)) (.mul (.atom 5) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.lit 720) (.atom 2)) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 5)))) (.mul (.mul (.lit 1536) (.atom 0)) (.mul (.atom 5) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))))) (.add (.add (.mul (.mul (.lit 3072) (.atom 0)) (.mul (.atom 5) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 5)))) (.mul (.mul (.lit 16896) (.atom 3)) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.lit 22304) (.atom 7)) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.add (.mul (.mul (.lit 36352) (.atom 1)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 4)))) (.mul (.mul (.neg (.lit 12288)) (.mul (.atom 0) (.atom 5))) (.mul (.atom 7) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 5)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 11616)) (.mul (.atom 2) (.pow (.atom 0) 2))) (.mul (.pow (.atom 10) 2) (.mul (.pow (.atom 6) 5) (.pow (.atom 7) 2)))) (.mul (.mul (.neg (.lit 11520)) (.mul (.atom 1) (.atom 5))) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.neg (.lit 4672)) (.mul (.atom 1) (.atom 3))) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 2)))) (.mul (.mul (.neg (.lit 3072)) (.mul (.atom 0) (.atom 5))) (.mul (.atom 7) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))))) (.add (.add (.mul (.mul (.neg (.lit 2496)) (.mul (.atom 2) (.atom 3))) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.mul (.mul (.neg (.lit 2304)) (.mul (.atom 2) (.atom 6))) (.mul (.pow (.atom 0) 4) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 4))))) (.add (.mul (.mul (.neg (.lit 768)) (.mul (.atom 6) (.pow (.atom 0) 2))) (.mul (.pow (.atom 1) 3) (.mul (.pow (.atom 5) 2) (.pow (.atom 10) 2)))) (.add (.mul (.mul (.neg (.lit 512)) (.mul (.atom 1) (.atom 2))) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.neg (.lit 384)) (.mul (.atom 1) (.atom 2))) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3)))))))))) (.add (.add (.add (.add (.add (.mul (.mul (.neg (.lit 96)) (.mul (.atom 6) (.pow (.atom 0) 4))) (.mul (.pow (.atom 1) 3) (.mul (.pow (.atom 2) 2) (.pow (.atom 10) 2)))) (.mul (.mul (.lit 528) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2))) (.mul (.pow (.atom 2) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.lit 544) (.mul (.atom 2) (.atom 6))) (.mul (.pow (.atom 0) 4) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 2)))) (.mul (.mul (.lit 624) (.mul (.atom 1) (.pow (.atom 0) 2))) (.mul (.pow (.atom 2) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))))) (.add (.add (.mul (.mul (.lit 1376) (.mul (.atom 1) (.atom 5))) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.lit 1536) (.mul (.atom 0) (.atom 3))) (.mul (.atom 5) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5))))) (.add (.mul (.mul (.lit 1536) (.mul (.atom 1) (.atom 3))) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 4)))) (.add (.mul (.mul (.lit 1920) (.mul (.atom 0) (.pow (.atom 1) 2))) (.mul (.pow (.atom 5) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.lit 3456) (.mul (.atom 2) (.pow (.atom 0) 2))) (.mul (.pow (.atom 10) 2) (.mul (.pow (.atom 6) 5) (.pow (.atom 7) 3)))))))) (.add (.add (.add (.mul (.mul (.lit 5696) (.mul (.atom 5) (.atom 6))) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 2)))) (.mul (.mul (.lit 6912) (.mul (.atom 3) (.atom 7))) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.lit 7488) (.mul (.atom 2) (.atom 7))) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 5)))) (.mul (.mul (.lit 9728) (.mul (.atom 1) (.atom 6))) (.mul (.atom 7) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 4)))))) (.add (.add (.mul (.mul (.lit 9984) (.mul (.atom 2) (.pow (.atom 0) 2))) (.mul (.pow (.atom 10) 4) (.mul (.pow (.atom 6) 5) (.pow (.atom 7) 2)))) (.mul (.mul (.lit 16256) (.mul (.atom 1) (.atom 6))) (.mul (.atom 7) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 2))))) (.add (.mul (.mul (.lit 20136) (.mul (.atom 2) (.atom 7))) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.add (.mul (.mul (.neg (.lit 16896)) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 7) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3)))) (.mul (.mul (.neg (.lit 10368)) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 7) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3))))))))) (.add (.add (.add (.add (.mul (.mul (.neg (.lit 3072)) (.mul (.atom 5) (.atom 6))) (.mul (.mul (.atom 7) (.pow (.atom 0) 3)) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 4)))) (.mul (.mul (.neg (.lit 2880)) (.mul (.atom 2) (.atom 5))) (.mul (.mul (.pow (.atom 0) 2) (.pow (.atom 1) 2)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.neg (.lit 1536)) (.mul (.atom 1) (.atom 3))) (.mul (.mul (.atom 5) (.pow (.atom 0) 2)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.neg (.lit 768)) (.mul (.atom 2) (.atom 3))) (.mul (.mul (.atom 7) (.pow (.atom 0) 2)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))))) (.add (.add (.mul (.mul (.neg (.lit 768)) (.mul (.atom 5) (.atom 6))) (.mul (.mul (.atom 7) (.pow (.atom 0) 3)) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 2)))) (.mul (.mul (.neg (.lit 384)) (.mul (.atom 1) (.atom 5))) (.mul (.mul (.atom 7) (.pow (.atom 0) 2)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.neg (.lit 192)) (.mul (.atom 2) (.atom 3))) (.mul (.mul (.atom 6) (.pow (.atom 0) 4)) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 2)))) (.add (.mul (.mul (.lit 192) (.mul (.atom 1) (.atom 7))) (.mul (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 2)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.mul (.mul (.lit 192) (.mul (.atom 7) (.pow (.atom 0) 3))) (.mul (.mul (.pow (.atom 1) 2) (.pow (.atom 2) 2)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))))))) (.add (.add (.add (.mul (.mul (.lit 384) (.mul (.atom 3) (.atom 5))) (.mul (.mul (.atom 6) (.pow (.atom 0) 3)) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 2)))) (.mul (.mul (.lit 576) (.mul (.atom 2) (.atom 5))) (.mul (.mul (.atom 6) (.pow (.atom 0) 3)) (.mul (.pow (.atom 1) 3) (.pow (.atom 10) 2))))) (.add (.mul (.mul (.lit 864) (.mul (.atom 0) (.atom 1))) (.mul (.mul (.atom 2) (.atom 5)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.add (.mul (.mul (.lit 1632) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 3) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.lit 2304) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.pow (.atom 0) 3) (.pow (.atom 10) 2)) (.mul (.pow (.atom 6) 3) (.pow (.atom 7) 2))))))) (.add (.add (.mul (.mul (.lit 4608) (.mul (.atom 2) (.atom 6))) (.mul (.mul (.atom 7) (.pow (.atom 0) 4)) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 4)))) (.mul (.mul (.lit 12288) (.mul (.atom 1) (.atom 5))) (.mul (.mul (.atom 7) (.pow (.atom 0) 2)) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.mul (.neg (.lit 768)) (.atom 2)) (.mul (.atom 5) (.atom 7))) (.mul (.mul (.pow (.atom 0) 2) (.pow (.atom 1) 2)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.add (.mul (.mul (.mul (.lit 384) (.atom 0)) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 5) (.atom 7)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.mul (.mul (.mul (.lit 384) (.atom 1)) (.mul (.atom 2) (.atom 3))) (.mul (.mul (.atom 7) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))))))))))
noncomputable def trialFactor1_0 : Expr68 := (.add (.neg (.lit 1)) (.mul (.lit 4) (.atom 7)))
noncomputable def trialCoeff1_1 : Expr68 := (.add (.add (.add (.add (.add (.mul (.lit 1116) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3))) (.mul (.mul (.neg (.lit 576)) (.atom 3)) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3)))) (.add (.mul (.mul (.neg (.lit 576)) (.pow (.atom 0) 3)) (.mul (.pow (.atom 3) 2) (.pow (.atom 6) 3))) (.mul (.mul (.neg (.lit 216)) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3))))) (.add (.add (.mul (.mul (.lit 36) (.atom 2)) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 5))) (.mul (.mul (.lit 1530) (.atom 1)) (.mul (.atom 6) (.pow (.atom 0) 4)))) (.add (.mul (.mul (.lit 2016) (.pow (.atom 0) 3)) (.mul (.pow (.atom 10) 4) (.pow (.atom 6) 3))) (.mul (.mul (.neg (.lit 2592)) (.atom 1)) (.mul (.atom 3) (.mul (.atom 6) (.pow (.atom 0) 4))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 2112)) (.atom 3)) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.neg (.lit 1296)) (.atom 1)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 2))))) (.add (.mul (.mul (.neg (.lit 294)) (.atom 2)) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 5)))) (.mul (.mul (.neg (.lit 144)) (.atom 0)) (.mul (.pow (.atom 1) 2) (.mul (.pow (.atom 5) 2) (.pow (.atom 6) 3)))))) (.add (.add (.mul (.mul (.neg (.lit 78)) (.pow (.atom 0) 3)) (.mul (.pow (.atom 1) 2) (.mul (.pow (.atom 2) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.neg (.lit 60)) (.atom 6)) (.mul (.pow (.atom 0) 4) (.mul (.pow (.atom 1) 3) (.pow (.atom 2) 2))))) (.add (.mul (.mul (.neg (.lit 18)) (.atom 1)) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 2) 2) (.pow (.atom 6) 5)))) (.add (.mul (.mul (.lit 72) (.atom 2)) (.mul (.atom 3) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 5)))) (.mul (.mul (.lit 282) (.atom 1)) (.mul (.atom 2) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3))))))))) (.add (.add (.add (.add (.mul (.mul (.lit 288) (.atom 1)) (.mul (.atom 5) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.lit 288) (.atom 1)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 3) 2))))) (.add (.mul (.mul (.lit 288) (.atom 6)) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 1) 3) (.pow (.atom 5) 2)))) (.mul (.mul (.lit 372) (.atom 2)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 1) 2)))))) (.add (.add (.mul (.mul (.lit 1152) (.atom 1)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 4)))) (.mul (.mul (.lit 2088) (.atom 5)) (.mul (.atom 6) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2))))) (.add (.mul (.mul (.neg (.lit 720)) (.mul (.atom 3) (.atom 5))) (.mul (.atom 6) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2)))) (.add (.mul (.mul (.neg (.lit 384)) (.mul (.atom 1) (.atom 3))) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 10) 2)))) (.mul (.mul (.neg (.lit 384)) (.mul (.atom 5) (.atom 6))) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 2)))))))) (.add (.add (.add (.mul (.mul (.neg (.lit 120)) (.mul (.atom 2) (.atom 5))) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 1) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.neg (.lit 36)) (.mul (.atom 0) (.atom 1))) (.mul (.atom 2) (.mul (.atom 5) (.pow (.atom 6) 5))))) (.add (.mul (.mul (.lit 24) (.mul (.atom 2) (.atom 3))) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 1) 2)))) (.mul (.mul (.lit 168) (.mul (.atom 2) (.atom 5))) (.mul (.atom 6) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 3)))))) (.add (.add (.mul (.mul (.lit 348) (.mul (.atom 1) (.atom 2))) (.mul (.atom 3) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3)))) (.mul (.mul (.lit 480) (.mul (.atom 2) (.atom 6))) (.mul (.pow (.atom 0) 4) (.mul (.pow (.atom 1) 2) (.pow (.atom 10) 2))))) (.add (.mul (.mul (.lit 528) (.mul (.atom 1) (.atom 2))) (.mul (.pow (.atom 0) 3) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3)))) (.add (.mul (.mul (.lit 576) (.mul (.atom 1) (.atom 3))) (.mul (.atom 5) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.lit 1056) (.mul (.atom 1) (.atom 5))) (.mul (.pow (.atom 0) 2) (.mul (.pow (.atom 10) 2) (.pow (.atom 6) 3))))))))))
noncomputable def trialFactor1_1 : Expr68 := (.add (.neg (.lit 7)) (.mul (.lit 8) (.pow (.atom 10) 2)))
noncomputable def trialCoeff1_2 : Expr68 := (.add (.add (.add (.mul (.lit 768) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3))) (.mul (.mul (.neg (.lit 5280)) (.atom 1)) (.mul (.atom 6) (.pow (.atom 0) 4)))) (.add (.mul (.mul (.neg (.lit 1008)) (.atom 3)) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3))) (.mul (.mul (.lit 126) (.atom 2)) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 5))))) (.add (.add (.mul (.mul (.neg (.lit 1260)) (.atom 5)) (.mul (.atom 6) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2)))) (.mul (.mul (.lit 105) (.atom 1)) (.mul (.atom 2) (.mul (.pow (.atom 0) 3) (.pow (.atom 6) 3))))) (.add (.mul (.mul (.lit 294) (.atom 2)) (.mul (.atom 6) (.mul (.pow (.atom 0) 4) (.pow (.atom 1) 2)))) (.add (.mul (.mul (.lit 504) (.atom 1)) (.mul (.atom 3) (.mul (.atom 6) (.pow (.atom 0) 4)))) (.mul (.mul (.lit 1008) (.atom 1)) (.mul (.atom 5) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 3))))))))
noncomputable def trialFactor1_2 : Expr68 := (.add (.lit 6) (.add (.mul (.lit 4) (.atom 3)) (.mul (.neg (.lit 2)) (.mul (.atom 1) (.atom 2)))))
noncomputable def trialCoeff1_3 : Expr68 := (.add (.add (.mul (.neg (.lit 1272)) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 3))) (.add (.mul (.mul (.neg (.lit 126)) (.atom 0)) (.mul (.atom 2) (.pow (.atom 6) 5))) (.mul (.mul (.lit 9312) (.atom 1)) (.mul (.atom 6) (.pow (.atom 0) 3))))) (.add (.add (.mul (.mul (.neg (.lit 504)) (.atom 0)) (.mul (.atom 1) (.mul (.atom 5) (.pow (.atom 6) 3)))) (.mul (.mul (.neg (.lit 168)) (.atom 2)) (.mul (.atom 6) (.mul (.pow (.atom 0) 3) (.pow (.atom 1) 2))))) (.add (.mul (.mul (.lit 336) (.atom 1)) (.mul (.atom 2) (.mul (.pow (.atom 0) 2) (.pow (.atom 6) 3)))) (.mul (.mul (.lit 1008) (.atom 5)) (.mul (.atom 6) (.mul (.pow (.atom 0) 2) (.pow (.atom 1) 2)))))))
noncomputable def trialFactor1_3 : Expr68 := (.add (.mul (.neg (.lit 1)) (.mul (.atom 0) (.add (.neg (.lit 4)) (.mul (.atom 1) (.atom 2))))) (.mul (.lit 2) (.mul (.atom 1) (.atom 5))))
noncomputable def trialRight1 : Expr68 :=
  .add trialBase1
    (.add (.add (.mul trialCoeff1_0 trialFactor1_0) (.mul trialCoeff1_1 trialFactor1_1))
      (.add (.mul trialCoeff1_2 trialFactor1_2) (.mul trialCoeff1_3 trialFactor1_3)))

theorem trialCheck1 : equal68 trialSub trialLeft1 trialRight1=true := by decide +kernel

theorem read_trialBase1 [CharZero F] (a b l p r w x t : F) :
    trialBase1.read (trialAt a b l p r w x t) = 8*(45*a^3*w*(71*a*b+98*w^2)/4) := by
  have z : trialBase1.read (trialAt a b l p r w x t) = ((((90:ℕ):F)*w)*((a^3)*((((98:ℕ):F)*(w^2))+(((71:ℕ):F)*(a*b))))) := rfl
  rw [z]
  push_cast
  field_simp
  ring

theorem read_trialFactor1_0 [CharZero F] (a b l p r w x t : F) :
    trialFactor1_0.read (trialAt a b l p r w x t) = 4*x-1 := by
  have z : trialFactor1_0.read (trialAt a b l p r w x t) = ((-((1:ℕ):F))+(((4:ℕ):F)*x)) := rfl
  rw [z]
  push_cast
  
  ring

theorem read_trialFactor1_1 [CharZero F] (a b l p r w x t : F) :
    trialFactor1_1.read (trialAt a b l p r w x t) = 8*t^2-7 := by
  have z : trialFactor1_1.read (trialAt a b l p r w x t) = ((-((7:ℕ):F))+(((8:ℕ):F)*(t^2))) := rfl
  rw [z]
  push_cast
  
  ring

theorem read_trialFactor1_2 [CharZero F] (a b l p r w x t : F) :
    trialFactor1_2.read (trialAt a b l p r w x t) = 4*p+6-2*b*l := by
  have z : trialFactor1_2.read (trialAt a b l p r w x t) = (((6:ℕ):F)+((((4:ℕ):F)*p)+((-((2:ℕ):F))*(b*l)))) := rfl
  rw [z]
  push_cast
  
  ring

theorem read_trialFactor1_3 [CharZero F] (a b l p r w x t : F) :
    trialFactor1_3.read (trialAt a b l p r w x t) = 2*b*r-a*(b*l-4) := by
  have z : trialFactor1_3.read (trialAt a b l p r w x t) = (((-((1:ℕ):F))*(a*((-((4:ℕ):F))+(b*l))))+(((2:ℕ):F)*(b*r))) := rfl
  rw [z]
  push_cast
  
  ring

theorem trialPos [CharZero F] (a b l p q r w x d e t f j o α z : F)
    (_na : a≠0) (_nb : b≠0) (hp : 4*p=12*α-12+8/z+2*b*l-4)
    (hq : q=0) (hr : 2*b*r=a*(b*l-4)) (ht : z*t^2=1)
    (hx : x=α*w) (hd : d= -α*(a*b+w^2)) (he : e=2*α*w*(a*b+w^2))
    (hf : f=t*x) (hj : j=t*(d+x^2)) (ho : o=t*(e+3*x*d+x^3))
    (hz : z= 8/7) (hα : α=1/4) :
    allShape a b l p q r w x d e t f j o = 45*a^3*w*(71*a*b+98*w^2)/4 := by
  have cα : 4*α-1 = 0 := by rw [hα];norm_num
  have ct : 8*t^2-7 = 0 := by
    rw [hz] at ht
    linear_combination 7*ht
  have cp : 4*p+6-2*b*l = 0 := by rw [hp,hα,hz];ring
  have cr : 2*b*r-a*(b*l-4)=0 := sub_eq_zero.mpr hr
  let ρ := trialAt a b l p r w α t
  have eq := expr_equal68 (trialAt a b l p r w α t) _ _ _ trialCheck1
  rw [trialForm] at eq
  change ((8:ℕ):F) *
      (let y := α*w
       let dd := -α*(a*b+w^2)
       let ee := 2*α*w*(a*b+w^2)
       allShape a b l p 0 r w y dd ee t (t*y) (t*(dd+y^2)) (t*(ee+3*y*dd+y^3))) =
      trialBase1.read ρ +
        (trialCoeff1_0.read ρ*trialFactor1_0.read ρ + trialCoeff1_1.read ρ*trialFactor1_1.read ρ +
          (trialCoeff1_2.read ρ*trialFactor1_2.read ρ + trialCoeff1_3.read ρ*trialFactor1_3.read ρ)) at eq
  dsimp only [ρ] at eq
  rw [read_trialBase1,read_trialFactor1_0,read_trialFactor1_1,read_trialFactor1_2,read_trialFactor1_3,
    cα,ct,cp,cr] at eq
  simp only [mul_zero,add_zero,Nat.cast_ofNat] at eq
  rw [hf,hj,ho,hq,hx,hd,he]
  exact mul_left_cancel₀ (show (8:F)≠0 by norm_num) eq

end QSR.Integration.Ord.AxisField.Lower.Fast0w
