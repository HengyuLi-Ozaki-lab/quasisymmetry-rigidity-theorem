import Level60_0
import Level60_1
import Small60

/-! Both limit equations are forced at the very same place as the earlier seven. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000

theorem finish_limits {F : Type} [Field F] {a b l z v t i A J X Y Z : F} (nz : a ≠ 0)
    (lo : limit60_0 a b l z v t i A J X = 0)
    (hi : limit60_1 a b l z v t i A J X Y Z = 0) :
    EndRows z 1 v t (b/a) (l/a) i A J X Y Z := by
  generalize hx : b/a = x
  generalize hy : l/a = y
  have hb := (div_eq_iff nz).mp hx
  have hl := (div_eq_iff nz).mp hy
  rw [hb,hl] at lo hi
  unfold limit60_0 at lo
  unfold limit60_1 at hi
  constructor
  · apply mul_left_cancel₀ nz
    rw [mul_zero]
    linear_combination lo
  · apply mul_left_cancel₀ nz
    rw [mul_zero]
    linear_combination hi

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable (f : Fiber δ (k h) (j h))

theorem no_trim : ¬ TrimFailure h r f := by
  rintro ⟨O,p,c,i,t,a,b,X,Y,Z,W,cu,_,hi,ht,ha,hb,hx,hy,hz,hw,_,_,_,_,_,_,known,z0,z1,bad⟩
  let pc : FirstCenter h O := ⟨p.base,p.nonzero,p.curv,p.shear,p.small,p.rate⟩
  obtain ⟨e0,e1⟩ := head_zero h r pc c known z0 z1
  have lo := (level60_0 h r pc c cu hi ht ha hb hx hy).unique e0
  have ul := (level60_1 h r pc c cu hi ht ha hb hx hy hz hw).unique e1
  have nz : putConstant pc.base (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  apply bad
  rw [map_div₀,map_div₀]
  exact finish_limits nz lo ul

theorem measured_four_bound (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    f.AlgebraicPair ∧ Algebra.trdeg ℂ (intrinsic h) ≤ 4 ∧ intrinsic h = L h 2 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have pair : f.AlgebraicPair := by
    by_contra bad
    exact no_trim h r f (trim_failure h r f rows mf (five_of_not_pair h r f rows mf bad))
  exact ⟨pair,(pair_iff_four h r f rows mf).mp pair,
    stabilizes _ _ _ (f.acceleration_iff.mp pair)⟩

end QSR.Integration.Ord.AxisField.Fast
