import Actual137
import Transfer137
import Finish137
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

theorem branch137 {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ z₃ u₃ : ResidueField O} {i : ℂ}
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
    q = -2 := by
  intro a A Z J ρ E T V G t q rGT rV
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
  let c : Side137 O σ := ⟨mem,ri,ng,nz₀,rz,rA⟩
  obtain ⟨hp,hm,hn⟩ := three_rows137 h r co c rows na nA nd₀ nz₀ (substitution133 h r chart)
  have xx : Reduces O (X136.eval σ / σ 13) (-(q^2+8*q+20)/2) := by
    simp only [X136, Form65.eval, Int.cast_one, Int.cast_ofNat]
    exact hx
  exact finish137 h (σ:=σ) co tan nd scale mi c ra nr (actual_drive131 h r chart)
    rx rg nq xx hv hu hp hm hn

end QSR.Integration.Ord.AxisField.Lower
