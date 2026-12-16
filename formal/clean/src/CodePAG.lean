import BaseAG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAG
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

noncomputable def scaledRawP : Form65 :=
    (.add (.add (.add (.add (.mul (.mul (.lit 4) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j x0AG 2) (powHW1j localStep 2))))
    (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (powHW1j (.atom 14) 2) (.mul x0AG (powHW1j localStep 2)))))
    (.add (.mul (.mul (.lit 8) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.atom 14) (.mul (powHW1j x0AG 3) localStep)))
    (.mul (.mul (.lit 8) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x0AG) (.mul x1AG localStep)))))
    (.add (.add (.mul (.mul (.lit 4) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul x1AG localStep)))
    (negHW1j (.mul (.mul (.lit 32) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x0AG 2) x1AG)))))
    (.add (.mul (.mul (.lit 16) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x0AG x2AG)))
    (.add (.mul (.mul (.lit 16) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (powHW1j x1AG 2)))
    (negHW1j (.mul (.mul (.lit 20) (powHW1j (.atom 2) 2)) (.mul (powHW1j x0AG 2) (.mul v0AG (powHW1j localStep 2)))))))))
    (.add (.add (.add (.mul (.mul (.lit 28) (powHW1j (.atom 2) 2)) (.mul x0AG (.mul v1AG (powHW1j localStep 2))))
    (.mul (.mul (.lit 4) (powHW1j (.atom 2) 2)) (.mul x1AG (.mul v0AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 4) (powHW1j (.atom 2) 2)) (.mul v2AG (powHW1j localStep 2))))
    (.add (.mul (.mul (.lit 1) (.mul (.atom 2) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j v0AG 2) (powHW1j localStep 2))))
    (.mul (.mul (.lit 2) (.mul (.atom 1) (.atom 14))) (.mul x0AG (.mul (powHW1j v0AG 2) localStep))))))
    (.add (.add (.mul (.mul (.lit 2) (.mul (.atom 1) (.atom 14))) (.mul v0AG (.mul v1AG localStep)))
    (negHW1j (.mul (.mul (.lit 8) (.atom 14)) (.mul x0AG (.mul v0AG v1AG)))))
    (.add (.mul (.mul (.lit 4) (.atom 14)) (.mul v0AG v2AG))
    (.add (.mul (.lit 4) (.mul (.atom 14) (powHW1j v1AG 2)))
    (.mul (.lit 3) (.mul (powHW1j v0AG 3) (powHW1j localStep 2))))))))

noncomputable def leadP {F : Type} [_root_.Field F] (a t p f j s z z1 z2 z3 u : F) : F :=
    ((((4*(a^2))*((t^2)*(p*u)))+
    ((-((8*t)*(p*(s*z))))+
    ((8*t)*(p*(s*z1)))))+
    (((4*t)*(f*(s*z)))+
    ((-((8*t)*(s*z1)))+
    ((4*t)*(s*z2)))))

noncomputable def leadCodeP : Form65 :=
    (.add (.add (.mul (.mul (.lit 4) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 10) (.atom 13))))
    (.add (negHW1j (.mul (.mul (.lit 8) (.atom 14)) (.mul (.atom 10) (.mul signForm2j (.atom 15)))))
    (.mul (.mul (.lit 8) (.atom 14)) (.mul (.atom 10) (.mul signForm2j (.atom 16))))))
    (.add (.mul (.mul (.lit 4) (.atom 14)) (.mul (.atom 11) (.mul signForm2j (.atom 15))))
    (.add (negHW1j (.mul (.mul (.lit 8) (.atom 14)) (.mul signForm2j (.atom 16))))
    (.mul (.mul (.lit 4) (.atom 14)) (.mul signForm2j (.atom 17))))))

noncomputable def corrP {F : Type} [_root_.Field F] (a t p f j s z z1 z2 z3 u : F) : F :=
    ((-((8*t)*(z*z1)))+
    (((4*t)*(z*z2))+
    (4*(t*(z1^2)))))

noncomputable def corrCodeP : Form65 :=
    (.add (negHW1j (.mul (.mul (.lit 8) (.atom 14)) (.mul (.atom 15) (.atom 16))))
    (.add (.mul (.mul (.lit 4) (.atom 14)) (.mul (.atom 15) (.atom 17)))
    (.mul (.lit 4) (.mul (.atom 14) (powHW1j (.atom 16) 2)))))

noncomputable def diffP : Form65 :=
  subHW1j scaledRawP (.mul (.atom 9) (.add leadCodeP (.mul (.atom 9) corrCodeP)))

set_option maxHeartbeats 4000000000
theorem checkedP : check138 2 0 diffP = true := by decide +kernel

theorem scaledRawP_eval (σ : ℕ → K) :
    scaledRawP.eval σ = scaledP2j (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (x0AG.eval σ) (x1AG.eval σ) (x2AG.eval σ) (x3AG.eval σ) (v0AG.eval σ) (v1AG.eval σ) (v2AG.eval σ) (v3AG.eval σ) (σ 9*σ 13) := by
  simp only [scaledRawP,scaledP2j,localStep_eval,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]

theorem leadCodeP_eval (σ : ℕ → K) :
    leadCodeP.eval σ = leadP (σ 2) (σ 14) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 13) := by
  simp only [leadCodeP,leadP,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_zero]

theorem corrCodeP_eval (σ : ℕ → K) :
    corrCodeP.eval σ = corrP (σ 2) (σ 14) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 13) := by
  simp only [corrCodeP,corrP,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_zero]


end QSR.Integration.Ord.AxisField.Lower.OriginAG
