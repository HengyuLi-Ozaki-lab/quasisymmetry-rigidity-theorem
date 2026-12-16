import Data114
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 49000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


private theorem pairLin114 (x y z j I X Y r : K)
    (sq : I^2= -1) (e : z=x+I*y) (f : j=x-I*y) :
    2*r*(X*x+Y*y)=(X-I*Y)*(r*z)+(X+I*Y)*(r*j) := by
  rw [e,f]
  linear_combination 2*r*Y*y*sq

theorem proj114 {co : ConstantsIn O} {v b d : ResidueField O} {i : ℂ}
    (chart : Chart95 h r O co v η i b d)
    (j : ℕ) (s X Y q : K) :
    let a := realInclusion m.a
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let G := a*ρ/(2*(k h)⁻¹^2*J)
    let D := disc94 h r
    let I := algebraMap ℂ K i
    let x := read55 h r (vec97 j).1
    let y := read55 h r (vec97 j).2
    2*s*a*(ρ^(j+1)*((k h)^2*(X*x+Y*y+q))/D/Z) =
      2*s*(X-I*Y)/Z*G*(ρ^j*δ^[j] Z/Z)+
      2*s*(X+I*Y)/Z*(J/Z)*G*(ρ^j*δ^[j] J/J)+
      4*s*q/Z^2*G*ρ^j := by
  intro a Z J ρ G D I x y
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨ii,_,_,_,_,_,_,_,_,fact,nz,nj,_⟩ := chart
  change Z*J=D at fact
  change Z≠0 at nz
  change J≠0 at nj
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  obtain ⟨e,f⟩ := split_vec97 h r i j
  have sq : I^2= -1 := by unfold I; rw [← map_pow,ii,map_neg,map_one]
  have p := pairLin114 x y (δ^[j] Z) (δ^[j] J) I X Y (ρ^j) sq e f
  rw [← fact]
  calc
    _ = 2*s*G/Z^2*(2*ρ^j*(X*x+Y*y)+2*ρ^j*q) := by
      unfold G
      rw [pow_succ]
      field_simp [nk,nj,nz]
      <;> ring
    _ = _ := by
      rw [p,show 2*s*(X+I*Y)/Z*(J/Z)*G*(ρ^j*δ^[j] J/J)=
          2*s*(X+I*Y)*G*(ρ^j*δ^[j] J)/Z^2 by
            calc
              _ = 2*s*(X+I*Y)*G*(ρ^j*δ^[j] J)/Z^2*(J/J) := by ring
              _ = _ := by rw [div_self nj,mul_one]]
      ring

end QSR.Integration.Ord.AxisField.Lower

