import Measured65
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))

/-! The 13 concrete tests are supplied by kernel reductions in Check65*.
They are stated separately here so this step never normalizes a large
field row during elaboration. -/
include p in
theorem transfer65 (cen : GeneralCenter h O) (e : residue O c.e = 1)
    (rows : FieldRows h r)
    (v0 : check65 4 (runCode (prow65 0)) (.lit 1) goal0_65 = true)
    (v1 : check65 5 (runCode (prow65 1)) (.lit 1) goal1_65 = true)
    (v2 : check65 6 (runCode (prow65 2)) (.lit 1) goal2_65 = true)
    (v3 : check65 7 (runCode (prow65 3)) (.lit 1) goal3_65 = true)
    (v4 : check65 8 (runCode (prow65 4)) (.lit 1) goal4_65 = true)
    (v5 : check65 5 (runCode (hrow65 0)) (.atom 0) goal5_65 = true)
    (v6 : check65 6 (runCode (hrow65 1)) (.atom 0) goal6_65 = true)
    (v7 : check65 7 (runCode (hrow65 2)) (.atom 0) goal7_65 = true)
    (v8 : check65 8 (runCode (hrow65 3)) (.atom 0) goal8_65 = true)
    (v9 : check65 6 (runCode (grow65 0)) (.lit 1) goal9_65 = true)
    (v10 : check65 7 (runCode (grow65 1)) (.lit 1) goal10_65 = true)
    (v11 : check65 8 (runCode (grow65 2)) (.lit 1) goal11_65 = true)
    (v12 : check65 9 (runCode (grow65 3)) (.lit 1) goal12_65 = true) :
    FirstVariations64 h p c := by
  intro Q s y hQ rQ dir
  have useRow := measured_test65 h r p c cen e Q s y hQ rQ dir
  apply goals65 (params65 h p) (residue O c.V) y
  · exact useRow 4 (prow65 0) (.lit 1) goal0_65 (trueP65 h r rows 0) (Or.inl rfl) (by decide) v0
  · exact useRow 5 (prow65 1) (.lit 1) goal1_65 (trueP65 h r rows 1) (Or.inl rfl) (by decide) v1
  · exact useRow 6 (prow65 2) (.lit 1) goal2_65 (trueP65 h r rows 2) (Or.inl rfl) (by decide) v2
  · exact useRow 7 (prow65 3) (.lit 1) goal3_65 (trueP65 h r rows 3) (Or.inl rfl) (by decide) v3
  · exact useRow 8 (prow65 4) (.lit 1) goal4_65 (trueP65 h r rows 4) (Or.inl rfl) (by decide) v4
  · exact useRow 5 (hrow65 0) (.atom 0) goal5_65 (trueH65 h r rows 0) (Or.inr rfl) (by decide) v5
  · exact useRow 6 (hrow65 1) (.atom 0) goal6_65 (trueH65 h r rows 1) (Or.inr rfl) (by decide) v6
  · exact useRow 7 (hrow65 2) (.atom 0) goal7_65 (trueH65 h r rows 2) (Or.inr rfl) (by decide) v7
  · exact useRow 8 (hrow65 3) (.atom 0) goal8_65 (trueH65 h r rows 3) (Or.inr rfl) (by decide) v8
  · exact useRow 6 (grow65 0) (.lit 1) goal9_65 (trueG65 h r rows 0) (Or.inl rfl) (by decide) v9
  · exact useRow 7 (grow65 1) (.lit 1) goal10_65 (trueG65 h r rows 1) (Or.inl rfl) (by decide) v10
  · exact useRow 8 (grow65 2) (.lit 1) goal11_65 (trueG65 h r rows 2) (Or.inl rfl) (by decide) v11
  · exact useRow 9 (grow65 3) (.lit 1) goal12_65 (trueG65 h r rows 3) (Or.inl rfl) (by decide) v12

end QSR.Integration.Ord.AxisField.Fast
