import PowerW4g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {M : IntermediateField ℂ K}
variable {r A E d w x : K}

noncomputable def Ratio (O : ValuationSubring K) (M : IntermediateField ℂ K) (r A E d : K) :=
  ∃ i j : ℕ, i ≠ 0 ∧ j ≠ 0 ∧ UnitAt O (E^i/A^j) ∧
    ModeW4b O r i (E^i/A^j) ∧ UnitAt O ((E*d)^i/A^j) ∧
    Steady O M r ((E*d)^i/A^j)

theorem Data.ratio (h : Data O M r A E d w) (k : RankOne O M A) (se : Reduces O E 0) :
    Ratio O M r A E d := by
  obtain ⟨i,j,ni,nj,u⟩ := k _ h.me h.e.2 se
  have e := (h.e.pow i).mul (h.a.pow j).inv
  have m := (h.ed.pow i).mul (h.a.pow j).inv
  simp only [mul_zero,mul_one,neg_zero,add_zero,one_div,←div_eq_mul_inv] at e m
  have v : UnitAt O ((E*d)^i/A^j) := by
    rw [mul_pow,←div_mul_eq_mul_div]
    exact u.mul (UnitAt.pow h.unit i)
  have b := m.1
  rw [Int.cast_zero] at b
  have q := b.mul (Reduces.self (⟨_,v.mem⟩ : O))
  change Reduces O (r*δ ((E*d)^i/A^j)/((E*d)^i/A^j)*((E*d)^i/A^j)) (0*_) at q
  rw [div_mul_cancel₀ _ v.ne,zero_mul] at q
  exact ⟨i,j,ni,nj,u,e,v,
    ⟨div_mem (pow_mem (mul_mem h.me h.md) _) (pow_mem h.mA _),v.mem,q⟩⟩

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

