import ResolveTM
import Slots0at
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
namespace CommonTQ
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL Normal0as
open Scale0at (deriv)
variable {χ t : ℂ} {r : Remaining}
variable {s z : K} {j : ℕ} {d A B₀ C V₀ : ResidueField O}

theorem speed (g : CommonTF.Clock h O s) :
    Normal0as.Clock (intrinsic h) O s (deriv s) := by
  have nv := g.de.nonzero one_ne_zero
  have act (x : K) : s*deriv s x=(δ s)⁻¹*(s*δ x) := by
    change s*((δ s)⁻¹*δ x)=_
    ring
  have v : Reduces O ((δ s)⁻¹) 1 := by simpa only [inv_one] using g.de.inv one_ne_zero
  refine ⟨g.co,g.me,g.se,?_,?_,?_,?_,?_⟩
  · exact inv_mul_cancel₀ nv
  · intro x hx
    exact mul_mem (inv_mem (intrinsic_stable h _ g.me)) (intrinsic_stable h _ hx)
  · intro x hx mx
    rw [act]
    simpa only [mul_zero] using v.mul (g.still x hx mx)
  · intro x hx
    rw [act,mul_div_assoc]
    exact O.toSubring.mul_mem (as_member v) (g.log x hx)
  · intro x hx nx sm d rd
    apply g.strict x hx nx sm
    have y := g.de.mul rd
    rw [act,mul_div_assoc,mul_inv_cancel_left₀ nv,one_mul] at y
    exact y

def ThirdTag (h : Ready u m) (r : Remaining) (O : ValuationSubring K) (t : ℂ) : Prop :=
  Scene h r O (-57904/3711) t ∧ t^2= -119795/3711 ∧ forceW0m m r=0

theorem third (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (ik : k h∉O) (iw : W h∉O) (ix : X h/k h∈O)
    (xi : Bound0y.tag m r= -169/2) :
    ∃ t, ThirdTag h r O t := by
  obtain ⟨x,t,g⟩ := scene r rows ends co ik iw ix
  rcases g.law with ⟨_,_,p⟩ | ⟨_,_,p⟩ | ⟨e,j,_⟩
  · rw [xi] at p;norm_num at p
  · rw [xi] at p;norm_num at p
  subst x
  exact ⟨t,g,j,(CommonTK.labels r rows ends co ik iw ix).1⟩

end CommonTQ
end QSR.Integration.Ord.AxisField.Lower
