import LawsGc
import ValueFastHGc
import ValueLeadHGc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGb Time0s
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 65000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e : K} {κ : ResidueField O}

theorem speed_limit (r : Remaining) (rows : FieldRows h r) (g : Chart h O e κ) :
    e*torque h ∈ O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  by_contra out
  let s := e^2*torque h
  let t := (e*torque h)⁻¹
  have ne := g.ne
  have nt0 : e*torque h≠0 := fun z => out (z.symm ▸ O.zero_mem)
  have nt := right_ne_zero_of_mul nt0
  have sm : Reduces O s 0 := ShearGb.fast g
  have tm : Reduces O t 0 := (small_iff (inv_ne_zero nt0)).mpr (by rw [inv_inv];exact out)
  have eq : e=s*t := by unfold s t;field_simp <;> ring
  have sc : s*t^2 = (torque h)⁻¹ := by unfold s t;field_simp <;> ring
  have xg := simple g (xmem h) g.hx
  have stx : ReadAt h O e (s*t) (X h) 1 0 := by rw [←eq];exact xg
  have mγ : s*t^2∈intrinsic h := by rw [sc];exact inv_mem (torsion_mem h)
  have nγ : s*t^2≠0 := by rw [sc];exact inv_ne_zero nt
  have t2 : Reduces O (s*t^2) 0 := smulW1f sm (O.pow_mem (as_member tm) 2)
  obtain ⟨v,pv,dv⟩ := strict_scale g mγ nγ t2
  have tγ : ReadAt h O e (s*t^2) (torque h) v 1 :=
    ⟨mγ,nγ,torsion_mem h,dv,by rw [sc,inv_mul_cancel₀ nt];exact Reduces.one O⟩
  have f : Frame O s t (1,1) (1,2) (symbolW0q h r) := by
    refine physical r g _ _ sm (.inl tm) eq ?_ ?_
    · change s^(1:ℤ)*t^(1:ℤ)*X h∈O
      rw [zpow_one,zpow_one]; exact as_member stx.value
    · change s^(1:ℤ)*t^(2:ℤ)*torque h∈O
      rw [zpow_one,show t^(2:ℤ)=t^2 from zpow_natCast t 2]
      exact as_member tγ.value
  exact no_fast pv (fastH_value r rows g f eq stx tγ)

theorem split (r : Remaining) (rows : FieldRows h r) (g : Chart h O e κ) :
    ∃ y, Reduces O (e*torque h) y ∧ (y=0 ∨ y^2+1=0) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨y,hy⟩ : ∃ y, Reduces O (e*torque h) y :=
    ⟨_,Reduces.self (O:=O) ⟨_,speed_limit r rows g⟩⟩
  have f : Frame O e 1 (1,1) (1,1) (symbolW0q h r) := by
    refine physical r g _ _ g.te (.inr ⟨rfl,rfl⟩) (mul_one _).symm ?_ ?_
    · change e^(1:ℤ)*(1:K)^(1:ℤ)*X h∈O
      rw [zpow_one,zpow_one,mul_one]; exact as_member g.hx
    · change e^(1:ℤ)*(1:K)^(1:ℤ)*torque h∈O
      rw [zpow_one,zpow_one,mul_one]; exact as_member hy
  have xg : ReadAt h O e (e*1) (X h) 1 0 := by rw [mul_one]; exact simple g (xmem h) g.hx
  have tg : ReadAt h O e (e*1) (torque h) 1 y := by rw [mul_one]; exact simple g (torsion_mem h) hy
  have e0 := leadH_value r rows g f (mul_one _).symm xg tg
  rw [mul_assoc] at e0
  exact ⟨y,hy,mul_eq_zero.mp ((mul_eq_zero.mp e0).resolve_left (by norm_num))⟩

end QSR.Integration.Ord.AxisField.Lower.ShearGc
