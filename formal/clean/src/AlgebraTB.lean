import LayerTB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTB
open FaceZ





variable {F : Type} [Field F] [CharZero F] {R i ξ D Y Q : F}

def Conditions {F : Type} [Field F] (R i ξ D Y Q : F) : Prop :=
  -R*(R*(ξ+4)+8)*Q -8*i*(2*D+3*R)*(R+1)*(D-R-2)*Y=0 ∧
  -i*(R+1)*(5*R^2+16*R+8)*Q
    -2*(R+1)*(2*D^3+13*D^2*R+12*D*R^2+8*D*R+8*D-63*R^3-24*R^2+12*R)*Y=0

theorem positive (pr : PosIW1i R) :
    R+1≠0 ∧ 5*R^2+16*R+8≠0 := by
  obtain ⟨x,hx,rfl⟩ := pr
  have a : ((x+1:ℚ):F)≠0 := Rat.cast_ne_zero.mpr (by positivity)
  have b : ((5*x^2+16*x+8:ℚ):F)≠0 := Rat.cast_ne_zero.mpr (by positivity)
  push_cast at a b
  exact ⟨a,b⟩

theorem nonzero (hi : i^2= -1) : i≠0 := by
  intro h
  rw [h] at hi
  norm_num at hi

theorem strict (pr : PosIW1i R) (hi : i^2= -1)
    (lo : PosIW1i (D+R-2)) (up : PosIW1i (R-D)) :
    ¬ Conditions R i ξ D 1 0 := by
  intro h
  have nz₁ : 2*D+3*R≠0 := by
    obtain ⟨x,hx,rfl⟩ := pr
    obtain ⟨b,hb,v⟩ := lo
    have nz : ((2*b+x+4:ℚ):F)≠0 := Rat.cast_ne_zero.mpr (by positivity)
    push_cast at nz
    convert nz using 1
    linear_combination 2*v
  have nz₂ : D-R-2≠0 := by
    obtain ⟨b,hb,v⟩ := up
    have nz : ((b+2:ℚ):F)≠0 := Rat.cast_ne_zero.mpr (by positivity)
    push_cast at nz
    convert neg_ne_zero.mpr nz using 1
    linear_combination -v
  have v : 8*i*(2*D+3*R)*(R+1)*(D-R-2)≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (nonzero hi)) nz₁)
      (positive pr).1) nz₂
  exact v (by linear_combination -h.1)

theorem solve (pr : PosIW1i R) (hi : i^2= -1) (h : Conditions R i ξ (2-R) Y 1) :
    (4+2*R-8*R^2)*ξ = 40+92*R+37*R^2 ∧
    Y≠0 ∧ 32*(R+1)*(4*R^2-R-2)*Y=i*(5*R^2+16*R+8) := by
  have p : -(R*(ξ+4)+8)+16*i*(R+1)*(R+4)*Y=0 := by
    apply mul_left_cancel₀ (nonzeroIW1i pr)
    linear_combination h.1
  have q : 32*(R+1)*(4*R^2-R-2)*Y=i*(5*R^2+16*R+8) := by
    apply mul_left_cancel₀ (positive pr).1
    linear_combination h.2
  refine ⟨?_,right_ne_zero_of_mul (q.symm ▸ mul_ne_zero (nonzero hi) (positive pr).2),q⟩
  apply mul_left_cancel₀ (nonzeroIW1i pr)
  linear_combination 2*(4*R^2-R-2)*p-i*(R+4)*q-(R+4)*(5*R^2+16*R+8)*hi

end CommonTB
end QSR.Integration.Ord.AxisField.Lower
