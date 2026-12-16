import P0x

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Spectrum0x
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}


theorem square {z : K} (hz : z^2∈O) : z∈O := by
  by_contra out
  obtain ⟨s,one,_,_⟩ := pole_inverse out
  have v := O.toSubring.mul_mem s.property hz
  rw [pow_two,←mul_assoc,one,one_mul] at v
  exact out v

theorem c_mem (h : Ready u m) (co : ConstantsIn O) : q68 h∈O :=
  O.toSubring.mul_mem (as_member (co.specialize (m.a:ℂ))) (as_member (co.specialize (m.b:ℂ)))

theorem Z_iff (co : ConstantsIn O) (ik : k h∈O) : P h∈O ↔ Z₀ h∈O := by
  have mc := O.toSubring.mul_mem (c_mem h co) (O.pow_mem ik 2)
  constructor
  · intro ip
    have t := O.toSubring.sub_mem ip mc
    unfold P U₀ at t
    rw [add_sub_cancel_left] at t
    exact t
  exact fun iz => O.toSubring.add_mem mc iz

theorem mass_mem_of_regular (co : ConstantsIn O) (ik : k h∈O) (ip : P h∈O) :
    mass h∈O := by
  have mk : U₀ h∈O := O.pow_mem ik 2
  apply square
  rw [conic]
  exact O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.mul_mem ip mk)
    (O.toSubring.mul_mem (c_mem h co) (O.pow_mem mk 2)))
    (O.pow_mem (as_member (co.specialize (m.a:ℂ))) 2)

theorem unit_regular (co : ConstantsIn O) (ik : k h∈O) (iu : (k h)⁻¹∈O)
    (iy : mass h∈O) : P h∈O := by
  apply (Z_iff co ik).mpr
  rw [Z₀,K₀,U₀,div_eq_mul_inv,←inv_pow]
  exact O.toSubring.mul_mem
    (O.toSubring.add_mem (O.pow_mem iy 2) (O.pow_mem (as_member (co.specialize (m.a:ℂ))) 2))
    (O.pow_mem iu 2)

theorem still_regular (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (ik : k h∈O) (iy : mass h∈O)
    (reg : ∀ z∈intrinsic h, δ z/z∈O)
    (still : ∀ z∈intrinsic h, z∈O → Reduces O (δ z) 0)
    (ty : Transcendental ℂ (mass h)) : P h∈O := by
  obtain ⟨_,_,_,rz,_⟩ := shape r rows co reg still ty (Reduces.self (⟨_,iy⟩:O)) ik
  exact (Z_iff co ik).mpr (as_member rz)

end QSR.Integration.Ord.AxisField.Lower.Spectrum0x
