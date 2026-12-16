import LawsGc
import ValueSubRGc
import ValueSubHGc
import ValueWaitRGc
import ValueFlatRGc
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

theorem subcritical (r : Remaining) (rows : FieldRows h r) (g : Chart h O e κ)
    (te : Reduces O (e*torque h) 0) : X h∈O ∧ torque h∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  by_contra bad
  obtain ⟨s,ms,ns,ss,ts,mx,mt,choice⟩ := choose_scale g te bad
  let t := e/s
  have eq : e=s*t := (mul_div_cancel₀ e ns).symm
  have f : Frame O s t (1,1) (0,0) (symbolW0q h r) := by
    refine physical r g _ _ ss (.inl ts) eq ?_ ?_
    · change s^(1:ℤ)*t^(0:ℤ)*X h∈O
      rw [zpow_one,zpow_zero,mul_one]; exact mx
    · change s^(1:ℤ)*t^(0:ℤ)*torque h∈O
      rw [zpow_one,zpow_zero,mul_one]; exact mt
  obtain ⟨d,pd,ds⟩ := strict_scale g ms ns ss
  obtain ⟨x,hx⟩ : ∃ x, Reduces O (s*X h) x := ⟨_,Reduces.self (O:=O) ⟨_,mx⟩⟩
  obtain ⟨y,hy⟩ : ∃ y, Reduces O (s*torque h) y := ⟨_,Reduces.self (O:=O) ⟨_,mt⟩⟩
  rcases choice with one | one
  · have z := subR_value r rows g f eq (v:=d) (x:=x) ⟨ms,ns,xmem h,ds,hx⟩
    obtain ⟨q,_,rfl⟩ := pd
    rw [one,no_linear q z] at hx
    exact one_ne_zero ((Reduces.one O).unique hx)
  · have z := subH_value r rows g f eq (v:=d) (y:=y) ⟨ms,ns,torsion_mem h,ds,hy⟩
    rw [one,no_linearT pd z] at hy
    exact one_ne_zero ((Reduces.one O).unique hy)

theorem flat (r : Remaining) (rows : FieldRows h r) (g : Chart h O e κ)
    (mx : X h∈O) (mt : torque h∈O) : Reduces O (X h) 0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨x,hx⟩ : ∃ x, Reduces O (X h) x := ⟨_,Reduces.self (O:=O) ⟨_,mx⟩⟩
  have f : Frame O e 1 (0,0) (0,0) (symbolW0q h r) := by
    refine physical r g _ _ g.te (.inr ⟨rfl,rfl⟩) (mul_one _).symm ?_ ?_
    · change e^(0:ℤ)*(1:K)^(0:ℤ)*X h∈O
      rw [zpow_zero,zpow_zero,one_mul,one_mul]; exact mx
    · change e^(0:ℤ)*(1:K)^(0:ℤ)*torque h∈O
      rw [zpow_zero,zpow_zero,one_mul,one_mul]; exact mt
  have z := flatR_value r rows g f (mul_one _).symm (regular (xmem h) hx)
  rwa [((mul_eq_zero.mp z).resolve_left (by norm_num))] at hx

theorem delay (r : Remaining) (rows : FieldRows h r) (g : Chart h O e κ)
    (mx : X h∈O) (mt : torque h∈O) : X h/e∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  by_contra out
  have nx : X h≠0 := fun z => out (by rw [z,zero_div]; exact O.zero_mem)
  have ng : e/X h≠0 := div_ne_zero g.ne nx
  have sm : Reduces O (e/X h) 0 := (small_iff ng).mpr (by rw [inv_div];exact out)
  have tm := flat r rows g mx mt
  have eq : e=(e/X h)*X h := (div_mul_cancel₀ _ nx).symm
  have f : Frame O (e/X h) (X h) (0,0) (-1,0) (symbolW0q h r) := by
    refine physical r g _ _ sm (.inl tm) eq ?_ ?_
    · change (e/X h)^(0:ℤ)*X h^(-1:ℤ)*X h∈O
      rw [zpow_zero,one_mul,zpow_neg_one,inv_mul_cancel₀ nx]; exact O.one_mem
    · change (e/X h)^(0:ℤ)*X h^(0:ℤ)*torque h∈O
      rw [zpow_zero,zpow_zero,one_mul,one_mul]; exact mt
  obtain ⟨v,pv,dv⟩ := strict_scale g (xmem h) nx tm
  have inv : ReadAt h O e (X h)⁻¹ (X h) (-v) 1 := by
    refine ⟨inv_mem (xmem h),inv_ne_zero nx,xmem h,?_,?_⟩
    · exact logInvW1jS nx dv
    rw [inv_mul_cancel₀ nx]; exact Reduces.one O
  have z := waitR_value r rows g f eq inv
  obtain ⟨q,_,rfl⟩ := pv
  rw [←Rat.cast_neg] at z
  exact one_ne_zero (no_linear (-q) z)

end QSR.Integration.Ord.AxisField.Lower.ShearGc
