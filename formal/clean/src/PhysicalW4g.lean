import CutoffW4g
import FixedW4g
import RatioW4g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 25000000
set_option maxRecDepth 197000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} {η : K}

theorem ratioBaseW4g {co : ConstantsIn O} {v w : ResidueField O}
    (fin : FiniteOver (intrinsic h) (Coefficients h))
    (hu : Reduces O (U h) v) (hw : Reduces O (W h) w)
    (st : Reduces O (k h)⁻¹ 0)
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
           AlgebraicIndependent ℂ ![w,v]) :
    Drift4d.RankOne O (intrinsic h) ((k h)⁻¹^2) := by
  have inc := Drift4d.onResidue (z:=![W h,U h]) (v:=![w,v]) co (by
    intro j
    fin_cases j
    · exact hw
    · exact hu) ind
  have one := Drift4d.rankOne inc (physical_eq67 h) (inv_ne_zero (inc_ne (curvature_nonzero h)))
    st fin.2.1
  exact one

theorem physicalW4g {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ z₃ u₃ : ResidueField O} {i : ℂ}
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3)
    (fin : FiniteOver (intrinsic h) (Coefficients h))
    (hu : Reduces O (U h) v) (vert : Vertical71 h O η)
    (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (hw : Reduces O (W h) w)
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
           AlgebraicIndependent ℂ ![w,v])
    (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (drive : Drive100 h r O η i b d u₁)
    (pZ : Reduces O (η^3*δ^[3] (big95 h i)/big95 h i) z₃)
    (pJ : Reduces O (η^3*δ^[3] (little95 h i)/little95 h i) u₃)
    (v1 : z₂/d^2=1) (t0 : u₁/d=0) (g1 : putConstant co (m.a:ℂ)*γ/(2*d)= -1)
    (tan : Tangent69 h O η) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := a*ρ/(2*A*J)
    let σ := slots131 (algebraMap ℂ K i) G a (realInclusion m.b) (realInclusion m.lam)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1))
      (realInclusion (r.p₂ 2)) A (1/(A*Z)) (W h) (T/G) (E/G^2) (V/G) (U/G) (F/G) (L/G)
    Edges139 O (extend133 h r σ) ∧ Limits140 O (extend133 h r σ) ∧
      Marks141 O (extend133 h r σ) ∧ Corrected141 O (extend133 h r σ) ∧
       GraphW4a O (extend133 h r σ) ∧ UnitsW4a O (extend133 h r σ) ∧
       ScalarW4b O (extend133 h r σ) ρ ∧
       Transport4c.Mixed O (intrinsic h) ρ E A (1/(A*Z)) (W h) ∧
       Transport4c.Rigid O E A (1/(A*Z)) (W h) ∧
       Drift4d.System O (intrinsic h) ρ (extend133 h r σ) ∧
       Drift4d.Expansion O (extend133 h r σ) ρ i m.a m.b m.lam r.K₀
         (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) ∧
       Drift4d.ExactSize O (intrinsic h) ρ A E (Drift4d.diffE (extend133 h r σ) ρ) ∧
       Drift4d.RankOne O (intrinsic h) A ∧ Drift4d.Cutoff O (intrinsic h) ρ ∧
       Drift4d.Ratio O (intrinsic h) ρ A E (1/(A*Z)) ∧
       Drift4d.Fixed O (intrinsic h) ρ co w := by
  intro a A Z J ρ E T V U F L G σ
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨mem,ng,rg,rx,rz,rv,ru,_,_⟩ := actual139 h r st hw chart pt drive pZ pJ v1 t0 g1 tan
  have ne : E ≠ 0 := drive.2.2.1
  obtain ⟨sq,hiv,_,nx,nd,_,_,_,_,_,nz,_,hZ,_⟩ := id chart
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have rA : Reduces O A 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have ri : (algebraMap ℂ K i)^2 = -1 := by
    rw [← map_pow,sq,map_neg,map_one]
  have nz₀ : E/G^2 ≠ 0 := div_ne_zero ne (pow_ne_zero _ ng)
  let ξ := extend133 h r σ
  have c : Base139 O ξ :=
    ⟨⟨extend_mem133 h r co σ mem,ri,nA,nz₀,rz,rA⟩,rg,rx,rv,ru⟩
  obtain ⟨ed,lim,marks,cor,graph,units,scalar,mixed,rigid,sys,ex,exactSize⟩ :=
    physicalW4f h r rows st hw ind chart pt drive pZ pJ v1 t0 g1 tan
  refine ⟨ed,lim,marks,cor,graph,units,scalar,mixed,rigid,sys,ex,exactSize,?_⟩
  have mi := extended138 h r (σ:=σ) (memory131 h r chart).1
  obtain ⟨data,_⟩ := Drift4d.chartData (σ:=ξ) co c mi hw (by
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    exact ind.transcendental 0) sys
  have one := ratioBaseW4g h (co:=co) fin hu hw st ind
  have scale : Reduces O (η/ρ) d := (lifts102 h r chart pt).1
  have nr : ρ ≠ 0 := (div_ne_zero_iff.mp (scale.nonzero nd)).2
  have e : Transport4c.base ξ = E := div_mul_cancel₀ _ (pow_ne_zero 2 ng)
  have ratio := data.ratio one (Transport4c.scale_base c).2
  change Drift4d.Ratio O (intrinsic h) ρ A (Transport4c.base ξ) (1/(A*Z)) at ratio
  rw [e] at ratio
  exact ⟨one,Drift4d.cutoff data.clock one,ratio,
    Drift4d.fixed h rank co st tan scale nr data.mw hw hu vert⟩

end QSR.Integration.Ord.AxisField.Lower
