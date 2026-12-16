import Block0W2e
import Block1W2e
import Block2W2e
import Block3W2e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 54000

variable {F : Type} [Field F]

noncomputable def kernelW2e (r : F) (v : MonW2e → F) : Prop :=
  blockW2e 9 (coeff0W2e r) v ∧ blockW2e 9 (coeff1W2e r) v ∧
  blockW2e 8 (coeff2W2e r) v ∧ blockW2e 7 (coeff3W2e r) v

noncomputable def excisedW2e (r : F) : Prop :=
  ∃ v : MonW2e → F, kernelW2e r v ∧
    v (13,0,0,0) = 0 ∧ v (12,0,1,0) = 0 ∧
    v (0,13,0,0) = 0 ∧ v (0,12,1,0) = 0 ∧ v (12,1,0,0) ≠ 0

theorem evalW2e (r s p c q : F)
    (h₀ : hom0W2e r s p c q = 0) (h₁ : hom1W2e r s p c q = 0)
    (h₂ : hom2W2e r s p c q = 0) (h₃ : hom3W2e r s p c q = 0) :
    kernelW2e r (vectorW2e s p c q) := by
  exact ⟨killW2e s p c q _ _ ((exact0W2e r s p c q).trans h₀),
    killW2e s p c q _ _ ((exact1W2e r s p c q).trans h₁),
    killW2e s p c q _ _ ((exact2W2e r s p c q).trans h₂),
    killW2e s p c q _ _ ((exact3W2e r s p c q).trans h₃)⟩

variable {r p c q : F} {v w : MonW2e → F}

theorem kernelW2e.reduce (a : F) (h : kernelW2e r v) (g : kernelW2e r w) :
    kernelW2e r (fun x => v x - a*w x) := by
  exact ⟨reduceW2e a h.1 g.1, reduceW2e a h.2.1 g.2.1,
    reduceW2e a h.2.2.1 g.2.2.1,reduceW2e a h.2.2.2 g.2.2.2⟩

noncomputable def smallW2e (r t : F) := vectorW2e 1 (-r*t) t (r*t*(2-t-2*r*t))
noncomputable def farW2e (t : F) := vectorW2e 0 1 t (-2)

theorem ksmallW2e (h : r*(c^2+4*c+2)=2) : kernelW2e r (smallW2e r c) :=
  evalW2e _ _ _ _ _ (finite0W2e _ _ h) (finite1W2e _ _ h)
    (finite2W2e _ _ h) (finite3W2e _ _ h)

theorem kfarW2e (h : r*c^2+1=0) : kernelW2e r (farW2e c) :=
  evalW2e _ _ _ _ _ (inf0W2e _ _ h) (inf1W2e _ _ h)
    (inf2W2e _ _ h) (inf3W2e _ _ h)

theorem weightsW2e (x y a b : F) (h : x ≠ y) :
    ∃ α β : F, a - α - β = 0 ∧ b - α*x - β*y = 0 := by
  let α := (b-a*y)/(x-y)
  have k : α*(x-y)=b-a*y := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  exact ⟨α,a-α,by ring,by linear_combination -k⟩

theorem collapseW2e {x y u t : F} (h : kernelW2e r (vectorW2e 1 p c q))
    (hf : p+r*c ≠ 0)
    (hx : r*(x^2+4*x+2)=2) (hy : r*(y^2+4*y+2)=2) (xy : x ≠ y)
    (hu : r*u^2+1=0) (ht : r*t^2+1=0) (ut : u ≠ t) :
    excisedW2e r := by
  obtain ⟨α,β,hab,hxy⟩ := weightsW2e x y 1 c xy
  let V : MonW2e → F := fun m => vectorW2e 1 p c q m -
    α*smallW2e r x m - β*smallW2e r y m
  have kV : kernelW2e r V := (h.reduce α (ksmallW2e hx)).reduce β (ksmallW2e hy)
  have zeroV : V (13,0,0,0)=0 := by simpa [V,smallW2e,vectorW2e] using hab
  have linearV : V (12,0,1,0)=0 := by simpa [V,smallW2e,vectorW2e] using hxy
  have fixed : V (12,1,0,0) = p+r*c := by
    simp [V,smallW2e,vectorW2e]
    linear_combination -r*hxy
  obtain ⟨γ,δ₀,hcd,hut⟩ := weightsW2e u t (V (0,13,0,0)) (V (0,12,1,0)) ut
  refine ⟨_, (kV.reduce γ (kfarW2e hu)).reduce δ₀ (kfarW2e ht), ?_, ?_, ?_, ?_, ?_⟩
  · rw [zeroV]; simp [farW2e,vectorW2e]
  · simp [farW2e,vectorW2e,linearV]
  · simpa [farW2e,vectorW2e] using hcd
  · simpa [farW2e,vectorW2e] using hut
  · rw [fixed]; simpa [farW2e,vectorW2e] using hf

end QSR.Integration.Ord.AxisField.Lower

