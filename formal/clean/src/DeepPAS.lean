import ActualAS
import BridgeP2l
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
noncomputable def deepRawP : Form65 :=
    (.add (.add (.add (.add (.add (.mul (.mul (.lit 2) (.mul (powHW1j (.atom 2) 3) (powHW1j (.atom 3) 2))) (.mul (.atom 4) (.mul (powHW1j (.atom 14) 2) (powHW1j localStep 3))))
    (.mul (.mul (.lit 4) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 6) (powHW1j localStep 3)))))
    (.add (negHW1j (.mul (.mul (.lit 16) (powHW1j (.atom 2) 3)) (.mul (.atom 3) (.mul (powHW1j (.atom 14) 2) (powHW1j localStep 3)))))
    (.mul (.mul (.lit 8) (.mul (powHW1j (.atom 2) 3) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j x0AG 2) (powHW1j localStep 2))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 16) (powHW1j (.atom 2) 3)) (.mul (.atom 4) (.mul (powHW1j x0AG 2) (powHW1j localStep 3)))))
    (negHW1j (.mul (.mul (.lit 8) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 3) 2))) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 8) (powHW1j localStep 3))))))
    (.add (.mul (.mul (.lit 2) (.mul (powHW1j (.atom 2) 2) (.atom 3))) (.mul (.mul (.atom 4) (powHW1j (.atom 1) 2)) (.mul (powHW1j (.atom 14) 2) (powHW1j localStep 3))))
    (.add (.mul (.mul (.lit 4) (.mul (powHW1j (.atom 2) 2) (.atom 3))) (.mul (.mul (.atom 4) (.atom 14)) (.mul v0AG (powHW1j localStep 3))))
    (negHW1j (.mul (.mul (.lit 12) (.mul (powHW1j (.atom 2) 2) (.atom 3))) (.mul (.mul (.atom 1) (powHW1j (.atom 14) 2)) (.mul (.atom 7) (powHW1j localStep 3)))))))))
    (.add (.add (.add (negHW1j (.mul (.mul (.lit 4) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 4) 2))) (.mul (.mul (.atom 1) (.atom 14)) (.mul x0AG (powHW1j localStep 3)))))
    (negHW1j (.mul (.mul (.lit 8) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 1) 2))) (.mul (powHW1j (.atom 14) 2) (.mul (.atom 6) (powHW1j localStep 3))))))
    (.add (.mul (.mul (.lit 8) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 1) 2) (.mul (powHW1j (.atom 14) 2) (powHW1j localStep 3))))
    (.add (.mul (.mul (.lit 24) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (powHW1j (.atom 14) 2) (.mul x0AG (powHW1j localStep 2))))
    (.mul (.mul (.lit 16) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.atom 14) (.mul (powHW1j x0AG 3) localStep))))))
    (.add (.add (.mul (.mul (.lit 16) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul (.mul (.atom 14) x0AG) (.mul x1AG localStep)))
    (negHW1j (.mul (.mul (.lit 96) (.mul (powHW1j (.atom 2) 2) (.atom 1))) (.mul x0AG (.mul v0AG (powHW1j localStep 3))))))
    (.add (.mul (.mul (.lit 28) (powHW1j (.atom 2) 2)) (.mul (.atom 1) (.mul v1AG (powHW1j localStep 3))))
    (.add (.mul (.mul (.lit 8) (powHW1j (.atom 2) 2)) (.mul (powHW1j (.atom 14) 2) (.mul x1AG localStep)))
    (negHW1j (.mul (.mul (.lit 16) (.mul (powHW1j (.atom 2) 2) (.atom 14))) (.mul (.atom 6) (.mul v0AG (powHW1j localStep 3))))))))))
    (.add (.add (.add (.add (negHW1j (.mul (.mul (.lit 64) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul (powHW1j x0AG 2) x1AG))))
    (.mul (.mul (.lit 32) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul x0AG x2AG))))
    (.add (.mul (.mul (.lit 32) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (powHW1j x1AG 2)))
    (.mul (.mul (.lit 24) (powHW1j (.atom 2) 2)) (.mul (.atom 14) (.mul v0AG (powHW1j localStep 3))))))
    (.add (.add (negHW1j (.mul (.mul (.lit 40) (powHW1j (.atom 2) 2)) (.mul (powHW1j x0AG 2) (.mul v0AG (powHW1j localStep 2)))))
    (.mul (.mul (.lit 56) (powHW1j (.atom 2) 2)) (.mul x0AG (.mul v1AG (powHW1j localStep 2)))))
    (.add (.mul (.mul (.lit 8) (powHW1j (.atom 2) 2)) (.mul x1AG (.mul v0AG (powHW1j localStep 2))))
    (.add (negHW1j (.mul (.mul (.lit 8) (powHW1j (.atom 2) 2)) (.mul v2AG (powHW1j localStep 2))))
    (.mul (.mul (.lit 4) (.mul (.atom 2) (.atom 3))) (.mul (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 14) 2)) (.mul (.atom 8) (powHW1j localStep 3))))))))
    (.add (.add (.add (.mul (.mul (.lit 8) (.mul (.atom 2) (.atom 3))) (.mul (.mul (.atom 14) (.atom 8)) (.mul v0AG (powHW1j localStep 3))))
    (.mul (.mul (.lit 2) (.mul (.atom 2) (.atom 3))) (.mul (.atom 14) (.mul (powHW1j v0AG 2) (powHW1j localStep 2)))))
    (.add (negHW1j (.mul (.mul (.lit 4) (.atom 2)) (.mul (.atom 4) (.mul (powHW1j v0AG 2) (powHW1j localStep 3)))))
    (.add (.mul (.mul (.lit 12) (.mul (.atom 2) (.atom 1))) (.mul (.mul (.atom 14) (.atom 7)) (.mul v0AG (powHW1j localStep 3))))
    (.mul (.mul (.lit 4) (.mul (.atom 1) (.atom 14))) (.mul x0AG (.mul (powHW1j v0AG 2) localStep))))))
    (.add (.add (.mul (.mul (.lit 4) (.mul (.atom 1) (.atom 14))) (.mul v0AG (.mul v1AG localStep)))
    (negHW1j (.mul (.mul (.lit 16) (.atom 14)) (.mul x0AG (.mul v0AG v1AG)))))
    (.add (.mul (.mul (.lit 8) (.atom 14)) (.mul v0AG v2AG))
    (.add (.mul (.lit 8) (.mul (.atom 14) (powHW1j v1AG 2)))
    (.mul (.lit 6) (.mul (powHW1j v0AG 3) (powHW1j localStep 2)))))))))

theorem deepRawP_eval (σ : ℕ → K) :
    deepRawP.eval σ = scaledP2l (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (x0AG.eval σ) (x1AG.eval σ) (x2AG.eval σ) (x3AG.eval σ) (v0AG.eval σ) (v1AG.eval σ) (v2AG.eval σ) (v3AG.eval σ) (σ 9*σ 13) := by
  simp only [deepRawP,scaledP2l,localStep_eval,negHW1j_eval,subHW1j_eval,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,mul_evalHW1j,add_evalHW1j,Int.cast_one,Int.cast_ofNat]


variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {σ : ℕ → K} {s : ℂ} {r : Remaining}

theorem deepP (a : Physical h s O r σ)
    (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : W h ∈ O) (hu : U h ∈ O) (ht : (X h)⁻¹*k h^2 ∈ O) :
    Tiny134 O ((X h)⁻¹^3) (deepRawP.eval σ) := by
  have q := tinyP2l r rows co st g hw hu ht
  rw [weightP2l] at q
  have C := a.old
  rw [deepRawP_eval,C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,C.x0,C.x1,C.x2,C.x3,C.v0,C.v1,C.v2,C.v3,C.at9]
  exact q

end QSR.Integration.Ord.AxisField.Lower.OriginAS
