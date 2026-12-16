import Source0ak
import Layer20aj

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Four0ak
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah Double0aj
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}
open EndW0r
variable {f y : ResidueField O} {β : ℚ}

theorem baseFrame (g : Flow h O f y) (r : Remaining)
    (van : m.lam=0 ∧ r.p₂ 1=0) (sm : Reduces O z 0) (nz : z≠0) :
    Frame O (k h) z (k h) lead none0 none0 (symbolW0q h r) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have fr : Frame O (k h) z (k h) (wt (-1) 2 2) none0 none0 (symbolW0q h r) := by
    rw [←unslot]
    unfold none0
    refine Cone0ag.frame r g.toBase g.hk sm g.hk nk nz nk ?_ ?_ g.hw ?_ (torsion_mem h)
    · rw [zpow_neg_one,zpow_zero,zpow_zero,mul_one,mul_one,inv_mul_cancel₀ nk]
    · rw [zpow_ofNat,zpow_zero,zpow_zero,mul_one,mul_one]
    · rw [zpow_ofNat,zpow_zero,zpow_zero,mul_one,mul_one]
      exact as_member g.spin_read
  refine ⟨fr.co,fr.sm,fr.tm,fr.um,fr.ns,fr.nt,fr.nu,fr.nz,fr.unit,?_⟩
  intro j hj
  by_cases special : j=4 ∨ j=7
  · have zj : symbolW0q h r j=0 := by
      rcases special with rfl|rfl
      · change realInclusion m.lam=0;rw [van.1,map_zero]
      change realInclusion (r.p₂ 1)=0;rw [van.2,map_zero]
    rw [zj,mul_zero]
    exact O.zero_mem
  rw [lead,if_neg special]
  exact fr.bounds j hj

theorem relative (g : Sample h O s i ι β) : s/k h^2∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have na : realInclusion m.a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have ni : i≠0 := g.ri.nonzero g.ni
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have ra : Reduces O (realInclusion m.a) (label g.co m.a) := g.co.specialize _
  have v := (g.zz.sub g.zw).div ((two.mul g.ri).mul ra)
    (mul_ne_zero (mul_ne_zero two_ne_zero g.ni) g.na)
  convert as_member v using 1
  unfold Z₂ A
  field_simp
  ring

theorem source_bound (d : Flow h O f y) (g : Sample h O s i ι β)
    (r : Remaining) (rows : FieldRows h r) (van : m.lam=0 ∧ r.p₂ 1=0) :
    Reduces O (s^(10:ℤ)*(s^3)^(-1:ℤ)*(s*ShearGd.Z h i)^(-1:ℤ)*
      pval (focus h r) sourceF) 0 := by
  have v0 := cached r rows 0
  have eq0 : runCode (equationsT1 0) = CellsV.snap12912 := CellsV.valueF2V
  rw [←cacheV_correct,eq0] at v0
  have c := (pval_spec _ (basis_ne h r) (plant sourceF)).plus ((runCode_spec h r scaleF).mul v0).neg
  rw [mul_zero,neg_zero,add_zero,plant_eval] at c
  have up := (baseFrame d r van g.iz (inv_ne_zero g.nz)).transfer c boundF
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ns := g.ns
  have nz := g.nz
  convert smulW1f up (O.pow_mem (relative g) 6) using 1
  simp only [zpow_neg_one,zpow_one,zpow_zero,zpow_ofNat,mul_one]
  field_simp
  ring

end QSR.Integration.Ord.AxisField.Lower.Four0ak
