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

noncomputable def scaledRawH : Form65 :=
    (.add (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 624) (powHW1j (.atom 2) 4)) (.mul (powHW1j x0AG 4) (powHW1j localStep 2))))
    (.mul (.mul (.lit 1352) (powHW1j (.atom 2) 4)) (.mul (powHW1j x0AG 2) (.mul x1AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 376) (powHW1j (.atom 2) 4)) (.mul x0AG (.mul x2AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 376) (powHW1j (.atom 2) 4)) (.mul (powHW1j x1AG 2) (powHW1j localStep 2))))
    (negHW1j (.mul (.mul (.lit 24) (powHW1j (.atom 2) 4)) (.mul x3AG (powHW1j localStep 2)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul v0AG (powHW1j localStep 2)))))
    (negHW1j (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) x0AG) (.mul v1AG (powHW1j localStep 2))))))
    (.add (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) x1AG) (.mul v0AG (powHW1j localStep 2))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 192) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) x0AG) (.mul x1AG (powHW1j localStep 2)))))
    (.mul (.mul (.lit 72) (.mul (powHW1j (.atom 2) 3) (.atom 14))) (.mul (.mul (.atom 7) x0AG) (.mul x1AG (powHW1j localStep 2))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 60) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul v0AG (powHW1j localStep 2)))))
    (negHW1j (.mul (.mul (.lit 60) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) x0AG) (.mul v1AG (powHW1j localStep 2))))))
    (.add (.mul (.mul (.lit 60) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) x1AG) (.mul v0AG (powHW1j localStep 2))))
    (.add (.mul (.mul (.lit 60) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) x0AG) (.mul v0AG (powHW1j localStep 2))))
    (.mul (.mul (.lit 6) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (powHW1j (.atom 14) 2) (.mul v1AG (powHW1j localStep 2)))))))
    (.add (.add (.mul (.mul (.lit 84) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul v1AG localStep)))
    (.add (.mul (.mul (.mul (.lit 72) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.atom 14))) (.mul (.mul x0AG x1AG) (.mul v0AG localStep)))
    (.mul (.mul (.lit 60) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x0AG) (.mul v2AG localStep)))))
    (.add (negHW1j (.mul (.mul (.lit 60) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x2AG) (.mul v0AG localStep))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (powHW1j x0AG 2) (.mul v0AG localStep)))
    (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul x0AG (.mul v1AG localStep))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul x1AG (.mul v0AG localStep)))
    (negHW1j (.mul (.mul (.lit 6) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul v2AG localStep)))))
    (.add (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x0AG 2) v2AG))))
    (.add (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x0AG (.mul x1AG v1AG))))
    (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x0AG (.mul x2AG v0AG))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x0AG v3AG))))
    (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x1AG 2) v0AG))))
    (.add (negHW1j (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x1AG v2AG))))
    (.add (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x2AG v1AG)))
    (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x3AG v0AG)))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 96) (powHW1j (.atom 2) 2)) (.mul (powHW1j x0AG 2) (.mul (powHW1j v0AG 2) (powHW1j localStep 2)))))
    (.mul (.mul (.lit 308) (.mul (powHW1j (.atom 2) 2) x0AG)) (.mul v0AG (.mul v1AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 18) (powHW1j (.atom 2) 2)) (.mul x1AG (.mul (powHW1j v0AG 2) (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 82) (powHW1j (.atom 2) 2)) (.mul v0AG (.mul v2AG (powHW1j localStep 2)))))
    (negHW1j (.mul (.mul (.lit 70) (powHW1j (.atom 2) 2)) (.mul (powHW1j v1AG 2) (powHW1j localStep 2)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 3) (.mul (.atom 2) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j v0AG 3) (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.mul (.lit 48) (.atom 2)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) v0AG) (.mul v1AG (powHW1j localStep 2)))))
    (.mul (.mul (.lit 18) (.mul (.atom 2) (.atom 14))) (.mul (.mul (.atom 7) v0AG) (.mul v1AG (powHW1j localStep 2))))))
    (.add (negHW1j (.mul (.mul (.lit 15) (powHW1j (.atom 1) 2)) (.mul (.atom 14) (.mul (powHW1j v0AG 3) (powHW1j localStep 2)))))
    (.add (.mul (.mul (.lit 39) (.mul (.atom 1) (.atom 14))) (.mul (powHW1j v0AG 2) (.mul v1AG localStep)))
    (.mul (.lit 15) (.mul (powHW1j v0AG 4) (powHW1j localStep 2)))))))))

noncomputable def leadH {F : Type} [_root_.Field F] (a t p f j s z z1 z2 z3 u : F) : F :=
    (((((36*((a^2)*(t^2)))*(p*(s*u)))+
    (-((6*((a^2)*(t^2)))*(f*(s*u)))))+
    (((48*(a^2))*((t^2)*(s*u)))+
    (((48*(a^2))*(t*((p^2)*z)))+
    (-((48*(a^2))*(t*(p*z1)))))))+
    (((-((24*(a^2))*(t*(p*z2))))+
    (((48*(a^2))*(t*(f*z)))+
    ((24*(a^2))*(t*(f*z1)))))+
    (((24*(a^2))*(t*(j*z)))+
    ((-((48*(a^2))*(t*z2)))+
    (-((24*(a^2))*(t*z3)))))))

noncomputable def leadCodeH : Form65 :=
    (.add (.add (.add (.mul (.mul (.lit 36) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.atom 10) (.mul signForm2j (.atom 13))))
    (negHW1j (.mul (.mul (.lit 6) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (.atom 11) (.mul signForm2j (.atom 13))))))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul signForm2j (.atom 13))))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j (.atom 10) 2) (.atom 15))))
    (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 10) (.atom 16))))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 10) (.atom 17)))))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 11) (.atom 15))))
    (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 11) (.atom 16))))))
    (.add (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (.atom 12) (.atom 15))))
    (.add (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.atom 17))))
    (negHW1j (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.atom 18))))))))

noncomputable def corrH {F : Type} [_root_.Field F] (a t p f j s z z1 z2 z3 u : F) : F :=
    0

noncomputable def corrCodeH : Form65 :=
    (.lit 0)

noncomputable def diffH : Form65 :=
  subHW1j scaledRawH (.mul (.atom 9) (.add leadCodeH (.mul (.atom 9) corrCodeH)))

set_option maxHeartbeats 4000000000
theorem checkedH : check138 2 0 diffH = true := by decide +kernel

theorem scaledRawH_eval (σ : ℕ → K) :
    scaledRawH.eval σ = scaledH2j (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (x0AG.eval σ) (x1AG.eval σ) (x2AG.eval σ) (x3AG.eval σ) (v0AG.eval σ) (v1AG.eval σ) (v2AG.eval σ) (v3AG.eval σ) (σ 9*σ 13) := by
  simp only [scaledRawH,scaledH2j,localStep_eval,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]

theorem leadCodeH_eval (σ : ℕ → K) :
    leadCodeH.eval σ = leadH (σ 2) (σ 14) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 13) := by
  simp only [leadCodeH,leadH,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_zero]

theorem corrCodeH_eval (σ : ℕ → K) :
    corrCodeH.eval σ = corrH (σ 2) (σ 14) (σ 10) (σ 11) (σ 12) (signForm2j.eval σ) (σ 15) (σ 16) (σ 17) (σ 18) (σ 13) := by
  simp only [corrCodeH,corrH,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat,Int.cast_zero]


end QSR.Integration.Ord.AxisField.Lower.OriginAG
