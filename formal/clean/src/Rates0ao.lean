import Locus0ao
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Finite0ao
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}

variable {α r N η : ℝ} {z : K}

theorem Balance.normal (g : Balance h O z r α N η) :
    let a := realInclusion (η - 3/2)
    let b := realInclusion (2*(1-N))
    let v := realInclusion r + realInclusion (3/2)*z - 2*q68 h*U₀ h
    mass h*(a*z + b*q68 h*U₀ h) = (X h-W h)*U₀ h*v := by
  have c := Finite0an.conicRate h
  rw [du,g.pn,map_add,real0,g.dz,g.dy] at c
  have mw : U₀ h*W h=mass h := rfl
  dsimp only
  simp only [map_sub,map_mul,map_one,map_div₀,map_ofNat]
  linear_combination c/2 + (realInclusion r + 3/2*z-2*q68 h*U₀ h)*mw

theorem Balance.left (g : Balance h O z r α N η) :
    Reduces O (U₀ h/z) 0 := by
  have na := (map_ne_zero realInclusion).mpr g.na
  have iz : (realInclusion α)⁻¹∈O := by
    simpa only [map_inv₀] using real_mem g.co (α⁻¹)
  convert smulW1f g.sz iz using 1
  have nz := g.nz
  field_simp
  linear_combination -g.sq

theorem Balance.rates (g : Balance h O z r α N η) :
    η=3/2 ∧ N=1 ∧ X h=W h := by
  let a := realInclusion (η - 3/2)
  let b := realInclusion (2*(1-N))
  let v := realInclusion r + realInclusion (3/2)*z - 2*q68 h*U₀ h
  have nv : v≠0 := by
    intro eq
    have sv := (tiny g.co (3/2) g.sz).sub (rev g.su (O.toSubring.mul_mem (num g.co 2) (c_mem h g.co)))
    have hr : r=0 := by
      apply constant_zero g.co
      convert sv.neg using 1
      · unfold v at eq;linear_combination eq
      · ring
    unfold v at eq
    rw [hr,map_zero,zero_add] at eq
    have z0 := rev g.left (O.toSubring.mul_mem (num g.co 2) (c_mem h g.co))
    have ab : (3:ℝ)/2=0 := by
      apply constant_zero g.co
      convert z0 using 1
      have nz := g.nz
      rw [←mul_div_assoc,eq_div_iff nz]
      exact sub_eq_zero.mp eq
    norm_num at ab
  have mv : v∈O :=
    O.toSubring.sub_mem (O.toSubring.add_mem (real_mem g.co r)
      (as_member (tiny g.co (3/2) g.sz)))
      (as_member (rev g.su (O.toSubring.mul_mem (num g.co 2) (c_mem h g.co))))
  have eq : mass h*(a*z+b*q68 h*U₀ h)=(X h-W h)*U₀ h*v := g.normal
  have a0 : η-3/2=0 := by
    apply constant_zero g.co
    apply kill g.ny
    have mb : b∈O := real_mem g.co _
    have val := O.toSubring.sub_mem (O.toSubring.mul_mem (as_member g.dx) mv)
      (O.toSubring.mul_mem (O.toSubring.mul_mem g.y mb) (c_mem h g.co))
    change Reduces O (mass h*a) 0
    convert smulW1f g.left val using 1
    have nz := g.nz
    field_simp
    linear_combination eq
  have az : a=0 := by unfold a;rw [a0,map_zero]
  rw [az,zero_mul,zero_add] at eq
  have core : mass h*(q68 h*b)=(X h-W h)*v := by
    apply mul_right_cancel₀ (NZ h)
    linear_combination eq
  have b0 : 2*(1-N)=0 := by
    apply constant_zero g.co
    apply kill (no_c g.co h)
    apply kill g.ny
    change Reduces O (mass h*(q68 h*b)) 0
    rw [core]
    exact smulW1f g.dx mv
  have bz : b=0 := by unfold b;rw [b0,map_zero]
  rw [bz,mul_zero,mul_zero] at core
  exact ⟨by linarith,by linarith,sub_eq_zero.mp ((mul_eq_zero.mp core.symm).resolve_right nv)⟩

end QSR.Integration.Ord.AxisField.Lower.Finite0ao
