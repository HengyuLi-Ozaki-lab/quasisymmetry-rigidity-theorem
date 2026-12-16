import CheckFlowW4d
import CheckObsW4d
import ColumnsW4d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {σ : ℕ → K} {r : K}

theorem read_sub (σ : ℕ → K) (a b : Form65) :
    (sub a b).eval σ = a.eval σ-b.eval σ := by
  change a.eval σ+((-1:ℤ):K)*b.eval σ=_
  rw [Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg]

theorem read_axis (σ : ℕ → K) :
    velX.eval σ = -(1+2*pc.eval σ+zc.eval σ)*xi.eval σ+σ 13*corrX.eval σ ∧
    velZ.eval σ = -(xi.eval σ+zc.eval σ*(1+pc.eval σ+zc.eval σ))+σ 13*corrZ.eval σ ∧
    velP.eval σ = -(1+pc.eval σ+zc.eval σ+xi.eval σ)*pc.eval σ+σ 13*corrP.eval σ ∧
    obs.eval σ = -(2+zc.eval σ)*(pc.eval σ*xi.eval σ) -
      (1+zc.eval σ-pc.eval σ)*(pc.eval σ*zc.eval σ)+σ 13*corrF.eval σ := by
  let x := xi.eval σ
  let z := zc.eval σ
  let p := pc.eval σ
  refine ⟨?_,?_,?_,?_⟩
  · change ((-1:ℤ):K)*((((1:ℤ):K)+(((2:ℤ):K)*p+z))*x) + σ 13*corrX.eval σ =
      -(1+2*p+z)*x+σ 13*corrX.eval σ
    push_cast
    ring
  · change ((-1:ℤ):K)*(x+z*(((1:ℤ):K)+(p+z)))+σ 13*corrZ.eval σ =
      -(x+z*(1+p+z))+σ 13*corrZ.eval σ
    push_cast
    ring
  · change ((-1:ℤ):K)*((((1:ℤ):K)+(p+(z+x)))*p)+σ 13*corrP.eval σ =
      -(1+p+z+x)*p+σ 13*corrP.eval σ
    push_cast
    ring
  · change ((-1:ℤ):K)*(p*((((2:ℤ):K)+z)*x+z*((((1:ℤ):K)+z)+((-1:ℤ):K)*p)))+
      σ 13*corrF.eval σ= -(2+z)*(p*x)-(1+z-p)*(p*z)+σ 13*corrF.eval σ
    push_cast
    ring

theorem measured (sq : σ 0^2= -1) (na : σ 2 ≠ 0)
    (law : ∀ i : ℕ, i < 16 → r*δ (σ i) = (drive131 i).eval σ)
    (zp : fullP133.eval σ = 0) (zh : fullH133.eval σ = 0) (zg : fullG133.eval σ = 0) :
    Field r (σ 13) (xi.eval σ) (zc.eval σ) (pc.eval σ) (corrX.eval σ)
      (corrZ.eval σ) (corrP.eval σ) (corrF.eval σ) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have dp := diff_spec131 law fullP133 goodP
  rw [zp,map_zero,mul_zero] at dp
  have ap : plus.eval σ = 0 := by
    change ((3:ℤ):K)*(diff131 drive131 fullP133).eval σ + fullH133.eval σ = 0
    rw [←dp,zh,mul_zero,zero_add]
  have am : minus.eval σ = 0 := by
    rw [minus,read_sub]
    change ((3:ℤ):K)*(diff131 drive131 fullP133).eval σ - fullH133.eval σ = 0
    rw [←dp,zh,mul_zero,sub_zero]
  have obs0 := exact_spec133 sq _ okObs
  rw [checkObs,read_sub] at obs0
  change ((36:ℤ):K)*σ 2*obs.eval σ - σ 1*(((3:ℤ):K)*fullG133.eval σ + ((-1:ℤ):K)*
    (nf.eval σ*plus.eval σ+(nl.eval σ*minus.eval σ+nu.eval σ*fullP133.eval σ)))=0 at obs0
  simp only [zg,ap,am,zp,mul_zero,add_zero,sub_zero] at obs0
  have ofield := (mul_eq_zero.mp obs0).resolve_left (mul_ne_zero (by norm_num) na)
  have vel (x y k : Form65) (ok : exact133 (checkVel x y k)=true) (good : good131 x=true) :
      D r (x.eval σ) = y.eval σ := by
    have z := exact_spec133 sq _ ok
    rw [checkVel,read_sub] at z
    change ((6:ℤ):K)*(sub (diff131 drive131 x) y).eval σ -
      σ 1*(plus.eval σ+k.eval σ*fullP133.eval σ)=0 at z
    rw [read_sub,← diff_spec131 law x good,zp,ap,mul_zero,zero_add,mul_zero,sub_zero] at z
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by norm_num))
  have vz := exact_spec133 sq _ okVelZ
  rw [checkZ,read_sub,read_sub,← diff_spec131 law zc goodZ] at vz
  change r*δ (zc.eval σ)-velZ.eval σ-σ 1*fullP133.eval σ = 0 at vz
  rw [zp,mul_zero,sub_zero] at vz
  obtain ⟨ex,ez,ep,eo⟩ := read_axis σ
  refine ⟨(vel _ _ _ okVelX goodX).trans ex,(sub_eq_zero.mp vz).trans ez,
    (vel _ _ _ okVelP goodPc).trans ep,?_⟩
  rw [eo] at ofield
  linear_combination -ofield

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

