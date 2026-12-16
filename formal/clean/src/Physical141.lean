import Correct141
import Marks141
import Unit141
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} {η : K}

theorem physical141 {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ z₃ u₃ : ResidueField O} {i : ℂ}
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
      Marks141 O (extend133 h r σ) ∧ Corrected141 O (extend133 h r σ) := by
  intro a A Z J ρ E T V U F L G σ
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨mem,ng,rg,rx,rz,rv,ru,_,_⟩ := actual139 h r st hw chart pt drive pZ pJ v1 t0 g1 tan
  have ne : E ≠ 0 := drive.2.2.1
  obtain ⟨sq,_,_,_,nd,_,_,_,_,_,nz,_⟩ := id chart
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have rA : Reduces O A 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have nr : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ri : (algebraMap ℂ K i)^2 = -1 := by
    rw [← map_pow,sq,map_neg,map_one]
  have na : a ≠ 0 := (map_ne_zero _).mpr m.a_ne
  have nd₀ : 1/(A*Z) ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero nA nz)
  have nz₀ : E/G^2 ≠ 0 := div_ne_zero ne (pow_ne_zero _ ng)
  let ξ := extend133 h r σ
  have c : Base139 O ξ :=
    ⟨⟨extend_mem133 h r co σ mem,ri,nA,nz₀,rz,rA⟩,rg,rx,rv,ru⟩
  obtain ⟨zp,zh,zg⟩ := lift_rows138 h r (σ:=σ) rows ri ng na nA nd₀ nz₀
    (substitution133 h r chart)
  obtain ⟨ed,lim⟩ := physical140 h r rows st hw chart pt drive pZ pJ v1 t0 g1 tan
  obtain ⟨_,_,_,_,y,ny,ry⟩ := chart130 h r chart
  have h0 : Reduces O (ξ 0) (putConstant co i) := co.specialize _
  have h4 : Reduces O (ξ 4) (putConstant co (m.lam:ℂ)) := co.specialize _
  have h5 : Reduces O (ξ 5) (putConstant co (r.K₀:ℂ)) := co.specialize _
  obtain ⟨q,nq,rq⟩ := force_unit141 (σ:=ξ) co ny ind (Complex.ofReal_ne_zero.mpr m.a_ne)
    h0 ra h4 h5 ry hw
  exact ⟨ed,lim,marks141 co c lim nq rq,correct141 co c lim ed ra nr zp zh zg⟩

end QSR.Integration.Ord.AxisField.Lower
