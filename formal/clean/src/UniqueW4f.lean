import PartsW4f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {w s x : K} {v : ResidueField O}

theorem independent (co : ConstantsIn O) (hw : Reduces O w v)
    (tw : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
          Transcendental ℂ v)
    {a b c : ℂ} (ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ y : ResidueField O, Reduces O (poly w a b c) y ∧ y ≠ 0 := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  refine ⟨_,(co.specialize a).add (hw.mul ((co.specialize b).add
    (hw.mul (co.specialize c)))),?_⟩
  intro e
  obtain ⟨ea,eb,ec⟩ := Transport4c.quad (a:=a) (b:=b) (c:=c) tw e
  exact ne.elim (fun h => h ea) (fun f => f.elim (fun h => h eb) (fun h => h ec))

theorem steadyCancel (co : ConstantsIn O) (hw : Reduces O w v)
    (tw : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
          Transcendental ℂ v)
    {a b c : ℂ} (ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (e : Tiny134 O s (x*poly w a b c)) : Tiny134 O s x := by
  obtain ⟨y,p,q⟩ := independent co hw tw ne
  rw [mul_comm] at e
  exact e.cancel p q

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

