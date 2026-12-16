import Raw74
import Slots70
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

noncomputable def S74 := q68 h + W h^2 + δ (W h)
noncomputable def J74 := δ (S74 h) + 2*X h*S74 h

theorem readS74 : read55 h r s73 = S74 h ∧ read55 h r X74 = X h ∧
    read55 h r W74 = W h ∧ read55 h r T74 = J74 h := by
  have p : read55 h r s73 = S74 h := by
    have one : δ (W h) = algebraMap ℂ K (m.a:ℂ)*δ^[1] (j h) := (scaled_rates68 h 1).symm
    unfold S74
    rw [one,shear h]
    rfl
  have q : read55 h r X74 = X h := by
    change (k h)⁻¹ * δ (k h) = δ (k h) / k h
    rw [div_eq_mul_inv,mul_comm]
  refine ⟨p,q,(shear h).symm,?_⟩
  change δ (read55 h r s73)+2*read55 h r X74*read55 h r s73 = J74 h
  rw [p,q]
  rfl

theorem readP74 : read55 h r rp74 =
    -(S74 h)^2*(-q68 h - 3*S74 h + 2*W h^2-2*W h*X h)+
    4*(S74 h*δ (J74 h) - J74 h*δ (S74 h))+
    ((10*W h*S74 h*J74 h-8*X h*S74 h*J74 h)+8*J74 h^2) := by
  obtain ⟨p,q,t,u⟩ := readS74 h r
  rw [← u,← p,← q,← t]
  rfl

theorem readH74 : read55 h r rh74 =
    -(S74 h)^3*(q68 h-5*S74 h+5*W h^2)+13*W h*S74 h^2*J74 h := by
  obtain ⟨p,_,t,u⟩ := readS74 h r
  rw [← u,← p,← t]
  rfl

theorem vanish74 (rows : FieldRows h r) : read55 h r HP74 = 0 := by
  have hp : read55 h r originalP59 = 0 := rowP_zero h r rows
  have hh : read55 h r originalH59 = 0 := hstar_read h r rows
  let a := realInclusion m.a
  let b := realInclusion m.b
  let c := 11*(a*b+(a*j h)^2)+6*(a*δ^[1] (j h))
  change -(4*a^3) * (read55 h r originalH59 +
      (k h^2*c/6)*read55 h r originalP59) +
    a^3*(a*realInclusion m.lam+2*realInclusion (r.p₂ 2))*read55 h r originalP59 = 0
  rw [hp,hh,mul_zero,zero_add,mul_zero,mul_zero,zero_add]

theorem mem74 : S74 h ∈ intrinsic h ∧ J74 h ∈ intrinsic h := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mw := l (first_coords h).2.1
  have mx := l (first_coords h).2.2.2
  have q : q68 h ∈ intrinsic h :=
    mul_mem ((intrinsic h).algebraMap_mem _) ((intrinsic h).algebraMap_mem _)
  have s : S74 h ∈ intrinsic h := add_mem (add_mem q (pow_mem mw 2)) (intrinsic_stable h _ mw)
  exact ⟨s,add_mem (intrinsic_stable h _ s) (mul_mem (mul_mem (natCast_mem _ 2) mx) s)⟩

end QSR.Integration.Ord.AxisField.Lower
