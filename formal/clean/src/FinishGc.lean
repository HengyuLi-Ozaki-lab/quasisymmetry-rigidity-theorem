import MoveGc
import SlowGc
import ValueCoreCGc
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

theorem exclusion (r : Remaining) (rows : FieldRows h r) (g : Chart h O e κ)
    (te : Reduces O (e*torque h) 0) : False := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨mx,mt⟩ := subcritical r rows g te
  have dm := delay r rows g mx mt
  obtain ⟨x,hx⟩ : ∃ x, Reduces O (X h/e) x := ⟨_,Reduces.self (O:=O) ⟨_,dm⟩⟩
  obtain ⟨y,hy⟩ : ∃ y, Reduces O (torque h) y := ⟨_,Reduces.self (O:=O) ⟨_,mt⟩⟩
  have f : Frame O e 1 (-1,0) (-1,0) (symbolW0q h r) := by
    refine physical r g _ _ g.te (.inr ⟨rfl,rfl⟩) (mul_one _).symm ?_ ?_
    · change e^(-1:ℤ)*(1:K)^(-1:ℤ)*X h∈O
      rw [zpow_neg_one,zpow_neg_one,inv_one,mul_one,mul_comm,←div_eq_mul_inv]; exact dm
    · change e^(0:ℤ)*(1:K)^(0:ℤ)*torque h∈O
      rw [zpow_zero,zpow_zero,one_mul,one_mul]; exact mt
  have xx : ReadAt h O e (e⁻¹*(1:K)⁻¹) (X h) (-1) x := by
    rw [inv_one,mul_one]; exact ratio g (xmem h) hx
  have conflict := coreC_value r rows g f (mul_one _).symm xx (regular (torsion_mem h) hy)
  have na : putConstant g.co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 na) conflict

theorem leading (r : Remaining) (rows : FieldRows h r) (g : Chart h O e κ) :
    ∃ y, Reduces O (e*torque h) y ∧ y^2+1=0 := by
  obtain ⟨y,hy,ha⟩ := ShearGc.split r rows g
  rcases ha with hz|eq
  · subst y; exact (exclusion r rows g hy).elim
  exact ⟨y,hy,eq⟩

end QSR.Integration.Ord.AxisField.Lower.ShearGc
