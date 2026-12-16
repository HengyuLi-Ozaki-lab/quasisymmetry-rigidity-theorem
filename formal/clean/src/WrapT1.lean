import ReadT1
import PhysicalT1
import ExtractT1
import TangentT1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5500000
set_option maxRecDepth 250000
attribute [local instance] czW1f
open PackT
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}


theorem common_checkedT1 (r : Remaining) (rows : FieldRows h r)
    (expansion : ExpansionT1) (check : inspectPlan equationsT1 totalT1 rhsT1 = true) : CommonT1 h := by
  intro O R g ok
  obtain ⟨_,eq,_⟩ := boundedN1p r rows g ok
  subst R
  letI : CharZero (ResidueField O) := g.co.characteristic
  let e := (X h)⁻¹
  have ne : e≠0 := g.ne
  have bound := resultT1 h r equationsT1 (physicalT1 r rows g ok) (vanishedT1 r rows)
    totalT1 rhsT1 check
  have divide (x : K) : e^11*x/e^3=e^8*x := by field_simp <;> ring
  have low : valT1 h r e/e^3∈O := by
    unfold valT1
    have nm := normalizeT1 e (k h) (X h) (δ (X h)) (W h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam)
      (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
      (realInclusion r.K₀) (inc (torsion h)) g.one
    rw [←raw_readT1 h r] at nm
    rw [←nm,divide]
    exact bound
  obtain ⟨w,v,hw,rb,_,q⟩ := fixedN1r r rows g ok g.co
  have mt : inc (torsion h)∈O := by
    have a := ((weightsN1s r rows g ok).2.2.2.1 0).2
    change e^(0:ℕ)*inc (torsion h)∈O at a
    rwa [pow_zero,one_mul] at a
  obtain ⟨gains,z⟩ := extractT1 r rows g ok low
    (fun mf nf fd rd bi xj => readT1 expansion r g hw mt mf nf fd rd bi xj)
  have nz := (mul_eq_zero.mp (rb.unique gains.1)).resolve_left (by norm_num : (16:ResidueField O)≠0)
  subst v
  unfold EquationN1r at q
  rw [q,zero_add,add_comm] at z
  refine ⟨gains,?_⟩
  intro co t rt
  rw [← hw.unique rt]
  exact z

end QSR.Integration.Ord.AxisField.Lower
