import StepsW4f
import UniqueW4f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {M : IntermediateField ℂ K}
variable {r s A E d w F L N : K} {v y : ResidueField O}

structure Data (O : ValuationSubring K) (M : IntermediateField ℂ K)
    (r A E d w : K) : Prop where
  clock : Transport4c.Clock O M r
  mA : A ∈ M
  me : E ∈ M
  md : d ∈ M
  mw : Steady O M r w
  unit : ∃ y : ResidueField O, Reduces O d y ∧ y ≠ 0
  free : ∃ v : ResidueField O, Reduces O w v ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant clock.co).toAlgebra
     Transcendental ℂ v)
  a : ModeW4b O r 0 A
  e : ModeW4b O r 1 E
  ad : ModeW4b O r (-1) (A*d)
  ed : ModeW4b O r 0 (E*d)

theorem Steady.poly (h : Steady O M r w) (co : ConstantsIn O) (x y z : ℂ) :
    Steady O M r (Drift4d.poly w x y z) :=
  (Steady.const co x).add (h.mul ((Steady.const co y).add (h.mul (Steady.const co z))))

noncomputable def Blocks (O : ValuationSubring K) (M : IntermediateField ℂ K)
    (r s A E F : K) : Prop :=
  ∃ X Y Z : K, Phase O M r s 0 X ∧ Phase O M r s (-1) Y ∧ Phase O M r s 1 Z ∧
    Tiny134 O s (F-(X+Y+Z)) ∧
    (Tiny134 O s X → Tiny134 O s Y → Tiny134 O s Z → Tiny134 O s A ∧ Tiny134 O s E)

theorem Data.blocks (h : Data O M r A E d w)
    (va : A/s ∈ O) (ve : E/s ∈ O) (sep : separated d w L N)
    (gap : Tiny134 O s (F-(A*L+E*N))) : Blocks O M r s A E F := by
  obtain ⟨x,y,z,u,v,b,c,f,nxz,nc,rfl,rfl⟩ := sep
  obtain ⟨η,rd,nd⟩ := h.unit
  obtain ⟨q,rw₀,tw⟩ := h.free
  have co := h.clock.co
  have vd := as_member rd
  have vad : A*d/s ∈ O := by rw [mul_div_right_comm]; exact O.mul_mem _ _ va vd
  have ved : E*d/s ∈ O := by rw [mul_div_right_comm]; exact O.mul_mem _ _ ve vd
  have xa := (h.mw.poly co x y 0).phase co h.mA va h.a
  have xe := (h.mw.poly co f 0 0).phase co (mul_mem h.me h.md) ved h.ed
  have ya := (h.mw.poly co u v z).phase co (mul_mem h.mA h.md) vad h.ad
  have ze := (h.mw.poly co b c 0).phase co h.me ve h.e
  refine ⟨_,_,_,xa.plus xe,ya,ze,?_,?_⟩
  · convert gap using 1
    ring
  intro hx hy hz
  have te := steadyCancel co rw₀ tw (.inr (.inl nc)) hz
  refine ⟨?_,te⟩
  rcases nxz with nx|nz
  · have ee : Tiny134 O s (E*d*poly w f 0 0) := by
      rw [mul_comm _ (poly w f 0 0),mul_comm E d]
      exact (te.mul vd).mul (h.mw.poly co f 0 0).val
    have g := hx.sub ee
    rw [add_sub_cancel_right] at g
    exact steadyCancel co rw₀ tw (.inl nx) g
  · have g := steadyCancel co rw₀ tw (.inr (.inr nz)) hy
    rw [mul_comm A d] at g
    exact g.cancel rd nd

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

