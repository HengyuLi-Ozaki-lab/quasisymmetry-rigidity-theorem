import Finish138
import Extend138
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} {η : K}

theorem ban138 {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ z₃ u₃ : ResidueField O} {i : ℂ}
    (rows : FieldRows h r) (tan : Tangent69 h O η)
    (st : Reduces O (k h)⁻¹ 0) (hw : Reduces O (W h) w)
    (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (drive : Drive100 h r O η i b d u₁)
    (pZ : Reduces O (η^3*δ^[3] (big95 h i)/big95 h i) z₃)
    (pJ : Reduces O (η^3*δ^[3] (little95 h i)/little95 h i) u₃)
    (gt : putConstant co (m.a:ℂ)*γ/(2*d) = -2*(u₁/d)) (nt : u₁/d ≠ 0) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let G := a*ρ/(2*A*J)
    let t := u₁/d
    let q := putConstant co (m.a:ℂ)*γ/(2*d)
    Reduces O ((G+2*T)/E) (t-4+5/t) → Reduces O (V/E) (2-5/t) →
    q = -2 → False := by
  intro a A Z J ρ E T V G t q rGT rV eq
  let U := ρ^2*δ^[2] J/J
  let F := ρ^3*δ^[3] Z/Z
  let L := ρ^3*δ^[3] J/J
  let σ := slots131 (algebraMap ℂ K i) G a (realInclusion m.b) (realInclusion m.lam)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1))
      (realInclusion (r.p₂ 2)) A (1/(A*Z)) (W h) (T/G) (E/G^2) (V/G) (U/G) (F/G) (L/G)
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨mem,ng,nq,rg,rx,rz,hx,hv,hu⟩ := actual137 h r st hw chart pt drive pZ pJ gt nt rGT rV
  have ne : E ≠ 0 := drive.2.2.1
  have scale := (lifts102 h r chart pt).1
  obtain ⟨sq,_,_,_,nd,_,_,_,_,_,nz,_⟩ := id chart
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have rA : Reduces O A 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have nr : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ri : (algebraMap ℂ K i)^2 = -1 := by
    rw [← map_pow,sq,map_neg,map_one]
  have mi := (memory131 h r chart).1
  have na : a ≠ 0 := (map_ne_zero _).mpr m.a_ne
  have nd₀ : 1/(A*Z) ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero nA nz)
  have nz₀ : E/G^2 ≠ 0 := div_ne_zero ne (pow_ne_zero _ ng)
  change Reduces O G q at rg
  rw [eq] at rg
  have rv := hv.mul rz
  have ru := hu.mul rz
  rw [div_mul_cancel₀ _ nz₀,mul_zero] at rv ru
  obtain ⟨_,_,_,_,y,ny,rd⟩ := chart130 h r chart
  let ξ := extend133 h r σ
  have c : Base138 O ξ :=
    ⟨⟨extend_mem133 h r co σ mem,ri,nA,nz₀,rz,rA⟩,rg,rx,rv,ru⟩
  obtain ⟨zp,zh,zg⟩ := lift_rows138 h r (σ:=σ) rows ri ng na nA nd₀ nz₀
    (substitution133 h r chart)
  exact finish138 h (σ:=ξ) co tan nd scale (extended138 h r (σ:=σ) mi) c ra nr rd ny
    (drive138 h r (σ:=σ) (actual_drive131 h r chart)) zp zh zg

end QSR.Integration.Ord.AxisField.Lower
