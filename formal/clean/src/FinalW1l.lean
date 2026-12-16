import BoundW1l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {x y z D : ResidueField O} {γ v : K}

noncomputable def FastEndW1l (h : Ready u m) (O : ValuationSubring K) : Prop :=
  let e := (U h)⁻¹
  let x := e * X h
  let y := e * δ (inc (torsion h)) / inc (torsion h)
  let z := e * k h^4 / (2*(realInclusion m.a)^2)
  Reduces O x 0 ∧ Reduces O y 0 ∧ Reduces O z 0 ∧ z≠0 ∧ ¬LoweringW1l O x y z

noncomputable def TestW1l (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (k h)⁻¹ 0 → U h∉O →
    FastEndW1l h O

theorem testW1l (prev : EndsW1k h) : TestW1l h := by
  intro O base st pu
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  have na : (m.a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr m.a_ne
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nu : U h≠0 := by intro e;rw [e] at pu; exact pu O.zero_mem
  have mc : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have ma : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have md := mc.mul (ma.pow 2)
  have nd := mul_ne_zero (two_ne_zero : (2:ResidueField O)≠0)
    (pow_ne_zero 2 ((map_ne_zero _).mpr na : putConstant co (m.a:ℂ) ≠ 0))
  have nz := div_ne_zero (mul_ne_zero (inv_ne_zero nu) (pow_ne_zero 4 nk)) (md.nonzero nd)
  obtain ⟨r,x,y,_⟩ := prev O base st pu
  rw [div_eq_inv_mul] at x r
  refine ⟨x,y,?_,nz,noBoundsW1l co nz⟩
  simpa only [zero_div] using r.div md nd

end QSR.Integration.Ord.AxisField.Lower
