import StateTF
import ControlTF
import VanTF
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
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {E s ρ x y z v : K} {d : ResidueField O}


variable {i χ : ℂ} {r : Remaining}


theorem Local.rigid (g : Local h O i χ) (r : Remaining) (rows : FieldRows h r)
    (xi : Bound0y.tag m r= -31/2) :
    Rigid h O (eps h i) (dx0 h i) (du0 h i χ) (dv0 h i χ) := by
  intro s ρ d p pd sd xx uu vv A B C rx ru rv
  exact (g.roots p xx uu vv rx ru rv).vanish r rows xi ((map_ne_zero _).mpr g.nc) pd sd

theorem Local.small (g : Local h O i χ) (r : Remaining) (rows : FieldRows h r)
    (xi : Bound0y.tag m r= -31/2) :
    dx0 h i/eps h i∈O ∧ du0 h i χ/eps h i∈O ∧ dv0 h i χ/eps h i∈O ∧
    gap (eps h i) (du0 h i χ)/eps h i^2∈O := by
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have me := g.clock.me
  have S {z : K} {c : ℂ} (r : Reduces O z (putConstant g.co c)) :
      Reduces O (z-turn c) 0 := by
    have r0 := r.sub (g.co.specialize c)
    rw [sub_self] at r0
    exact r0
  apply g.clock.second _ _ _ (S g.rx) (S g.ru) (S g.rv) (g.rigid r rows xi)
  · exact sub_mem (mul_mem me (frame_x h)) ((intrinsic h).algebraMap_mem _)
  · exact sub_mem (mul_mem me (pow_mem mk 2)) ((intrinsic h).algebraMap_mem _)
  exact sub_mem (shiftMem h i).2.1 ((intrinsic h).algebraMap_mem _)

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
