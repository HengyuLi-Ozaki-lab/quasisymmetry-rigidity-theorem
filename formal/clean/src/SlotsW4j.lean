import InsideW4j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 160000000
set_option maxRecDepth 74000
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem chartConstants (i : ℂ) (G A d t f v u₀ z k : K) :
    FixedSlots (extend133 h r (slots131 (algebraMap ℂ K i) G (realInclusion m.a)
      (realInclusion m.b) (realInclusion m.lam) (realInclusion r.K₀)
      (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
      A d (W h) t f v u₀ z k)) := by
  intro j hj
  rcases hj with ⟨lt,ne⟩|⟨lb,ub⟩
  · interval_cases j
    · exact ⟨i,rfl⟩
    · exact (ne rfl).elim
    · exact ⟨(↑m.a),rfl⟩
    · exact ⟨(↑m.b),rfl⟩
    · exact ⟨(↑m.lam),rfl⟩
    · exact ⟨(↑r.K₀),rfl⟩
    · exact ⟨(↑(r.p₂ 0)),rfl⟩
    · exact ⟨(↑(r.p₂ 1)),rfl⟩
    · exact ⟨(↑(r.p₂ 2)),rfl⟩
  · interval_cases j
    · exact ⟨(↑(r.m₂ 0)),rfl⟩
    · exact ⟨(↑(r.m₂ 1)),rfl⟩
    · exact ⟨(↑(r.m₂ 2)),rfl⟩
    · exact ⟨(↑(r.f₃ 0)),rfl⟩
    · exact ⟨(↑(r.f₃ 1)),rfl⟩
    · exact ⟨(↑(r.f₃ 2)),rfl⟩
    · exact ⟨(↑(r.f₃ 3)),rfl⟩
    · exact ⟨(↑r.n₂),rfl⟩
end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

