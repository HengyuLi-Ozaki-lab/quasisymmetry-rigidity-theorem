import Both46
import Assembly45

/-! In the dependent first layer, both velocities are now algebraic
without any face assumptions. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Third
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1900000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem algebraic_angular_chart (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (za : IsAlgebraic f.hub f.z) : f.AlgebraicPair := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  obtain ⟨am,c,mc,el⟩ := f.affine_motion za ds
  obtain ⟨σ,keep,hn,hs,he⟩ := measured_reality h f mf
  have s := f.no_affine_escape (measured_top h r f rows mf) ds am mc el σ keep hn hs he
  have old {x : K} (hx : x ∈ L h 1) : IsAlgebraic (L h 1) x :=
    isAlgebraic_algebraMap (A:=K) (⟨x,hx⟩ : L h 1)
  obtain ⟨a,b,ma,mb,eq⟩ := am
  refine ⟨s,?_⟩
  rw [eq]
  exact (old ma).add ((old mb).mul s)

theorem algebraic_radius (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (na : IsAlgebraic (L h 0) f.N) : f.s ∈ L h 1 ∧ f.m ∈ L h 1 ∧ intrinsic h = L h 1 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have sn : f.s ∈ L h 1 :=
    algebraic_derivative (layers_mono δ (k h) (j h) (show 0 ≤ 1 by decide))
      (fun _ hx => deriv_layer δ (k h) (j h) hx) f.Nz_mem.1 na
  have eq : f.radialField = L h 1 :=
    le_antisymm (f.radial_le.mpr ⟨sn,le_refl _⟩) f.first_radial
  have rat : f.m ∈ f.radialField := by
    by_contra out
    obtain ⟨hu,hv,_⟩ := uv_base h r
    have an : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
    exact (f.outside hu hv (div_ne_zero an
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (coeff h r).hk)))
      (measured_radial_test h r f rows mf) out).1 na
  exact ⟨sn,eq ▸ rat,(f.stable_radial mf.2.2.2.2.2.2.1 rat).1.trans eq⟩

theorem dependent_pair (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (dep : ¬ BaseIndependent h) : f.AlgebraicPair := by
  by_cases na : IsAlgebraic (L h 0) f.N
  · obtain ⟨s,n,_⟩ := algebraic_radius h r f rows mf na
    exact ⟨isAlgebraic_algebraMap (A:=K) (⟨_,s⟩ : L h 1),
      isAlgebraic_algebraMap (A:=K) (⟨_,n⟩ : L h 1)⟩
  exact algebraic_angular_chart h r f rows mf
    (by by_contra zt; exact dep (f.free_first na zt))

theorem dependent_closed (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (dep : ¬ BaseIndependent h) :
    f.AlgebraicPair ∧ intrinsic h = L h 2 ∧ L h 2 = f.radialField ∧ f.ell ∈ L h 2 ∧
    Algebra.trdeg ℂ (intrinsic h) = Algebra.trdeg ℂ (L h 1) ∧
    Algebra.trdeg ℂ (intrinsic h) ≤ 3 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have pair := dependent_pair h r f rows mf dep
  have alg := f.acceleration_iff.mp pair
  exact ⟨pair,stabilizes _ _ _ alg,(dependent_radial h r f rows mf dep).2.2.1,
    (f.ell_algebraic pair).1,degree_stabilizes _ _ _ alg,degree_three _ _ _ alg dep⟩

end QSR.Integration.Ord.AxisField
