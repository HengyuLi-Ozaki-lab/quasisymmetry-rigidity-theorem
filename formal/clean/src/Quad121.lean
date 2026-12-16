import Small119
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

/-- A quadratic leading residue can be transported without choosing a
section of the residue field. We subtract its lift before applying rate105. -/
theorem quad121 (co : ConstantsIn O) {ρ E T G w : K} {d t μ c u v : ResidueField O}
    (tan : Tangent69 h O η) (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (ng : G ≠ 0) (tiny : Reduces O (G^2/E) μ)
    (mt : T ∈ intrinsic h) (mg : G ∈ intrinsic h)
    (rt : Reduces O T 0) (rg : Reduces O G 0)
    (dT : Reduces O ((ρ*δ T-T)/E) u) (dG : Reduces O ((ρ*δ G-G)/E) v)
    (st : Reduces O (T/G) t) (sg : Reduces O (G/G) 1)
    (mw : w ∈ intrinsic h) (sw : Reduces O (w/E) c)
    (a b : ℕ) (eq : c= -(a*t*μ+b*t*t*μ)) : Reduces O (ρ*δ w/E) (2*c) := by
  have ra : Reduces O a (a:ResidueField O) := by simpa only [map_natCast] using co.specialize (a:ℂ)
  have rb : Reduces O b (b:ResidueField O) := by simpa only [map_natCast] using co.specialize (b:ℂ)
  have gt := prod119 ng tiny sg st
  have tt := prod119 ng tiny st st
  have ml := add_mem (add_mem mw (mul_mem (natCast_mem (intrinsic h) a) (mul_mem mg mt)))
    (mul_mem (natCast_mem (intrinsic h) b) (mul_mem mt mt))
  have se : Reduces O ((w+a*(G*T)+b*(T*T))/E) 0 := by
    convert (sw.add (ra.mul gt)).add (rb.mul tt) using 1 <;> try rw [eq]
    all_goals ring
  have q := rate105 h tan nd scale ml se
  simp only [map_add, Derivation.leibniz, smul_eq_mul, δ.map_natCast, mul_zero, add_zero] at q
  have g := ((dG.mul rt).add (dT.mul rg)).add (gt.add gt)
  have y := ((dT.mul rt).add (dT.mul rt)).add (tt.add tt)
  convert (q.sub (ra.mul g)).sub (rb.mul y) using 1 <;> try rw [eq]
  all_goals ring

end QSR.Integration.Ord.AxisField.Lower

