import ActualAS
import BridgeH2l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 4200000000
set_option maxRecDepth 195000
noncomputable def deepRawH : Form65 :=
    (.add (.add (.add (.add (.add (.add (.mul (.mul (.lit 84) (.mul (powHW1j (.atom 2) 4) (.atom 3))) (.mul (.mul (.atom 4) (.atom 14)) (.mul (powHW1j x0AG 2) (powHW1j localStep 3))))
    (.mul (.mul (.lit 72) (.mul (powHW1j (.atom 2) 4) (.atom 3))) (.mul (.mul (.atom 4) (.atom 14)) (.mul x1AG (powHW1j localStep 3)))))
    (.add (negHW1j (.mul (.mul (.lit 3328) (powHW1j (.atom 2) 4)) (.mul (.atom 1) (.mul (powHW1j x0AG 3) (powHW1j localStep 3)))))
    (.mul (.mul (.lit 3824) (.mul (powHW1j (.atom 2) 4) (.atom 1))) (.mul x0AG (.mul x1AG (powHW1j localStep 3))))))
    (.add (.add (.mul (.mul (.lit 216) (powHW1j (.atom 2) 4)) (.mul (.atom 1) (.mul x2AG (powHW1j localStep 3))))
    (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 4) (.atom 14))) (.mul (.atom 6) (.mul (powHW1j x0AG 2) (powHW1j localStep 3))))))
    (.add (negHW1j (.mul (.mul (.lit 288) (.mul (powHW1j (.atom 2) 4) (.atom 14))) (.mul (.atom 6) (.mul x1AG (powHW1j localStep 3)))))
    (.add (negHW1j (.mul (.mul (.lit 96) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.mul (powHW1j x0AG 2) (powHW1j localStep 3)))))
    (.mul (.mul (.lit 160) (powHW1j (.atom 2) 4)) (.mul (.atom 14) (.mul x1AG (powHW1j localStep 3))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 1248) (powHW1j (.atom 2) 4)) (.mul (powHW1j x0AG 4) (powHW1j localStep 2))))
    (.mul (.mul (.lit 2704) (powHW1j (.atom 2) 4)) (.mul (powHW1j x0AG 2) (.mul x1AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 752) (powHW1j (.atom 2) 4)) (.mul x0AG (.mul x2AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 752) (powHW1j (.atom 2) 4)) (.mul (powHW1j x1AG 2) (powHW1j localStep 2))))
    (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 4)) (.mul x3AG (powHW1j localStep 2)))))))
    (.add (.add (.mul (.mul (.lit 6) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 3) 2))) (.mul (.mul (.atom 4) (powHW1j (.atom 14) 2)) (.mul v0AG (powHW1j localStep 3))))
    (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 6)) (.mul v0AG (powHW1j localStep 3)))))
    (.add (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (powHW1j (.atom 14) 2) (.mul v0AG (powHW1j localStep 3)))))
    (.add (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) (.atom 8)) (.mul (powHW1j x0AG 2) (powHW1j localStep 3))))
    (.mul (.mul (.lit 144) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) (.atom 8)) (.mul x1AG (powHW1j localStep 3)))))))))
    (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul v0AG (powHW1j localStep 2)))))
    (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) x0AG) (.mul v1AG (powHW1j localStep 2))))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.mul (.atom 14) x1AG) (.mul v0AG (powHW1j localStep 2))))
    (.add (.mul (.mul (.lit 240) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 2) (.atom 14)) (.mul (powHW1j x0AG 2) (powHW1j localStep 3))))
    (negHW1j (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (.mul (.atom 1) (powHW1j (.atom 14) 2)) (.mul x0AG (powHW1j localStep 3))))))))
    (.add (.add (negHW1j (.mul (.mul (.mul (.lit 384) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) x0AG) (.mul x1AG (powHW1j localStep 2)))))
    (negHW1j (.mul (.mul (.lit 240) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul (powHW1j x0AG 2) (.mul v0AG (powHW1j localStep 3))))))
    (.add (negHW1j (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul x0AG (.mul v1AG (powHW1j localStep 3)))))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 3) (.atom 4))) (.mul x1AG (.mul v0AG (powHW1j localStep 3))))
    (.mul (.mul (.lit 216) (.mul (powHW1j (.atom 2) 3) (.atom 1))) (.mul (.mul (.atom 14) (.atom 7)) (.mul x1AG (powHW1j localStep 3))))))))
    (.add (.add (.add (.mul (.mul (.lit 36) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 14) 2))) (.mul (.atom 7) (.mul x0AG (powHW1j localStep 3))))
    (.mul (.mul (.lit 144) (.mul (powHW1j (.atom 2) 3) (.atom 14))) (.mul (.mul (.atom 7) x0AG) (.mul x1AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 3) 2))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul v0AG (powHW1j localStep 3)))))
    (.add (.mul (.mul (.mul (.lit 6) (powHW1j (.atom 2) 2)) (.mul (.atom 3) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2)) (.mul v0AG (powHW1j localStep 3))))
    (.mul (.mul (.lit 21) (.mul (powHW1j (.atom 2) 2) (.atom 3))) (.mul (.mul (.atom 4) (.atom 14)) (.mul (powHW1j v0AG 2) (powHW1j localStep 3)))))))
    (.add (.add (negHW1j (.mul (.mul (.mul (.lit 36) (powHW1j (.atom 2) 2)) (.mul (.atom 3) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 7)) (.mul v0AG (powHW1j localStep 3)))))
    (.mul (.mul (.lit 18) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 4) 2))) (.mul (.mul (.atom 1) (.atom 14)) (.mul v1AG (powHW1j localStep 3)))))
    (.add (negHW1j (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 6)) (.mul v0AG (powHW1j localStep 3)))))
    (.add (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (powHW1j (.atom 14) 2) (.mul v0AG (powHW1j localStep 3))))
    (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul v0AG (powHW1j localStep 2)))))))))))
    (.add (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) x0AG) (.mul v1AG (powHW1j localStep 2)))))
    (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (.mul (.atom 14) x1AG) (.mul v0AG (powHW1j localStep 2)))))
    (.add (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (powHW1j (.atom 14) 2) x0AG) (.mul v0AG (powHW1j localStep 2))))
    (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (powHW1j (.atom 14) 2) (.mul v1AG (powHW1j localStep 2))))))
    (.add (.add (.mul (.mul (.lit 168) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) (powHW1j x0AG 2)) (.mul v1AG localStep)))
    (.mul (.mul (.mul (.lit 144) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.atom 14))) (.mul (.mul x0AG x1AG) (.mul v0AG localStep))))
    (.add (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x0AG) (.mul v2AG localStep)))
    (.add (negHW1j (.mul (.mul (.lit 120) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x2AG) (.mul v0AG localStep))))
    (negHW1j (.mul (.mul (.lit 544) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul x0AG (.mul (powHW1j v0AG 2) (powHW1j localStep 3)))))))))
    (.add (.add (.add (.mul (.mul (.lit 584) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul v0AG (.mul v1AG (powHW1j localStep 3))))
    (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul (powHW1j x0AG 2) (.mul v0AG localStep))))
    (.add (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul x0AG (.mul v1AG localStep)))
    (.add (.mul (.mul (.lit 48) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 14) 2))) (.mul x1AG (.mul v0AG localStep)))
    (negHW1j (.mul (.mul (.lit 12) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul v2AG localStep)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 6) (.mul (powHW1j v0AG 2) (powHW1j localStep 3)))))
    (negHW1j (.mul (.mul (.lit 96) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x0AG 2) v2AG)))))
    (.add (negHW1j (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x0AG (.mul x1AG v1AG))))
    (.add (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul x0AG (.mul x2AG v0AG)))
    (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x0AG v3AG)))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit 96) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x1AG 2) v0AG)))
    (negHW1j (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x1AG v2AG)))))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x2AG v1AG)))
    (.add (.mul (.mul (.lit 48) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x3AG v0AG)))
    (.mul (.mul (.lit 36) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j v0AG 2) (powHW1j localStep 3)))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 192) (powHW1j (.atom 2) 2)) (.mul (powHW1j x0AG 2) (.mul (powHW1j v0AG 2) (powHW1j localStep 2)))))
    (.mul (.mul (.lit 616) (.mul (powHW1j (.atom 2) 2) x0AG)) (.mul v0AG (.mul v1AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 36) (powHW1j (.atom 2) 2)) (.mul x1AG (.mul (powHW1j v0AG 2) (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 164) (powHW1j (.atom 2) 2)) (.mul v0AG (.mul v2AG (powHW1j localStep 2)))))
    (negHW1j (.mul (.mul (.lit 140) (powHW1j (.atom 2) 2)) (.mul (powHW1j v1AG 2) (powHW1j localStep 2))))))))
    (.add (.add (.add (.mul (.mul (.mul (.lit 12) (.atom 2)) (.mul (.atom 3) (powHW1j (.atom 1) 2))) (.mul (.mul (powHW1j (.atom 14) 2) (.atom 8)) (.mul v0AG (powHW1j localStep 3))))
    (.mul (.mul (.lit 6) (.mul (.atom 2) (.atom 3))) (.mul (.mul (.atom 14) (.atom 8)) (.mul (powHW1j v0AG 2) (powHW1j localStep 3)))))
    (.add (negHW1j (.mul (.mul (.lit 6) (.mul (.atom 2) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j v0AG 3) (powHW1j localStep 2)))))
    (.add (.mul (.mul (.lit 60) (.mul (.atom 2) (.atom 4))) (.mul (.mul (powHW1j (.atom 1) 2) (.atom 14)) (.mul (powHW1j v0AG 2) (powHW1j localStep 3))))
    (negHW1j (.mul (.mul (.mul (.lit 96) (.atom 2)) (.mul (.atom 4) (.atom 1))) (.mul (.mul (.atom 14) v0AG) (.mul v1AG (powHW1j localStep 2))))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 60) (.atom 2)) (.mul (.atom 4) (.mul (powHW1j v0AG 3) (powHW1j localStep 3)))))
    (.mul (.mul (.lit 36) (.mul (.atom 2) (.atom 14))) (.mul (.mul (.atom 7) v0AG) (.mul v1AG (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 30) (powHW1j (.atom 1) 2)) (.mul (.atom 14) (.mul (powHW1j v0AG 3) (powHW1j localStep 2)))))
    (.add (.mul (.mul (.lit 78) (.mul (.atom 1) (.atom 14))) (.mul (powHW1j v0AG 2) (.mul v1AG localStep)))
    (.mul (.lit 30) (.mul (powHW1j v0AG 4) (powHW1j localStep 2))))))))))

theorem deepRawH_eval (σ : ℕ → K) :
    deepRawH.eval σ = scaledH2l (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (x0AG.eval σ) (x1AG.eval σ) (x2AG.eval σ) (x3AG.eval σ) (v0AG.eval σ) (v1AG.eval σ) (v2AG.eval σ) (v3AG.eval σ) (σ 9*σ 13) := by
  simp only [deepRawH,scaledH2l,localStep_eval,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]


variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {σ : ℕ → K} {s : ℂ} {r : Remaining}

theorem deepH (a : Physical h s O r σ)
    (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : (X h)⁻¹*k h^2 ∈ O) :
    Tiny134 O ((X h)⁻¹^3) (deepRawH.eval σ) := by
  have q := tinyH2l r rows co st g hw hu ht
  rw [weightH2l] at q
  have C := a.old
  rw [deepRawH_eval,C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,C.x0,C.x1,C.x2,C.x3,C.v0,C.v1,C.v2,C.v3,C.at9]
  exact q

end QSR.Integration.Ord.AxisField.Lower.OriginAS
