import SizeW4f
import ChartW4f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 680000000
set_option maxRecDepth 197000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} {η : K}

theorem physicalW4f {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ z₃ u₃ : ResidueField O} {i : ℂ}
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
       Drift4d.ExactSize O (intrinsic h) ρ A E (Drift4d.diffE (extend133 h r σ) ρ) := by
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
  obtain ⟨ed,lim,marks,cor,graph,units,scalar,mixed,rigid,sys,ex⟩ :=
    physicalW4e h r rows st hw ind chart pt drive pZ pJ v1 t0 g1 tan
  refine ⟨ed,lim,marks,cor,graph,units,scalar,mixed,rigid,sys,ex,?_⟩
  have mi := extended138 h r (σ:=σ) (memory131 h r chart).1
  obtain ⟨data,mF⟩ := Drift4d.chartData (σ:=ξ) co c mi hw (by
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    exact ind.transcendental 0) sys
  have nd0 : 1/(A*Z) ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero nA nz)
  obtain ⟨L,N,sep,gap⟩ := Drift4d.obtainSeries (σ:=ξ) rfl rfl rfl rfl rfl rfl rfl rfl
    sq m.a_ne nd0 ex
  have e : Transport4c.base ξ = E := div_mul_cancel₀ _ (pow_ne_zero 2 ng)
  rw [←e]
  apply Drift4d.exactSize data.clock nA data.e.2 mF
  intro s ma me
  have g := O.mul_mem _ _ me (O.pow_mem (as_member (c.gv.inv (neg_ne_zero.mpr one_ne_zero))) 2)
  have mt : ξ 13/s ∈ O := by
    unfold Transport4c.base at g
    convert g using 1
    rw [mul_div_right_comm,inv_pow,mul_assoc,mul_inv_cancel₀
      (pow_ne_zero 2 (c.gv.nonzero (neg_ne_zero.mpr one_ne_zero))),mul_one]
  exact data.blocks ma me sep (gap s ⟨ma,mt⟩)

end QSR.Integration.Ord.AxisField.Lower
