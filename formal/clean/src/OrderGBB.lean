import ScaledBB
import BridgeGAT
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {σ : ℕ → K} {s : ℂ} {r : Remaining}

theorem order4G (a : Physical h s O r σ)
    (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : W h ∈ O) (hu : U h ∈ O) {t : ResidueField O}
    (ht : Reduces O ((X h)⁻¹*k h^2) t) (nt : t≠0) :
    deepRawG.eval σ/((X h)⁻¹)^4∈O := by
  have q := FourthAT.readG r rows co st g hw hu (as_member ht)
  rw [weightG2l,FourthAT.weightG] at q
  have C := a.old
  have z : FourthAT.lowG (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (x0AG.eval σ) (x1AG.eval σ) (x2AG.eval σ) (x3AG.eval σ) (v0AG.eval σ) (v1AG.eval σ) (v2AG.eval σ) (v3AG.eval σ) (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2)) (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2)) (realInclusion (r.f₃ 3)) (realInclusion (r.n₂)) ∈ O :=
    exprMember (scaledMember co a) FourthAT.wtG
  rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,C.x0,C.x1,C.x2,C.x3,C.v0,C.v1,C.v2,C.v3] at z
  rw [deepRawG_eval,C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,C.x0,C.x1,C.x2,C.x3,C.v0,C.v1,C.v2,C.v3,C.at9]
  exact back4 g.ne q z (as_member (ht.inv nt)) (ht.nonzero nt)

end QSR.Integration.Ord.AxisField.Lower.OriginAS
