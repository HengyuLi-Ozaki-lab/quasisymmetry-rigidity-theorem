import Seed49

/-! One extra scale protects the proof against a pole of the unknown
third curvature derivative. The first curl will make this scale a unit. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable (h : Ready u m) {O : ValuationSubring K}

structure FirstCenter (O : ValuationSubring K) : Prop where
  base : ConstantsIn O
  nonzero : δ (k h) ≠ 0
  curv : Reduces O (k h) 1
  shear : Reduces O (j h) 0
  small : Reduces O ((δ (k h))⁻¹) 0
  rate : Reduces O (δ (j h)) 0

variable (p : FirstCenter h O) (c : FastChart O (fastU h) (fastV h))
  (d : JerkChart O ((c.e:K)^2*fastT h)) (z : JerkChart O (scaledJet h c.e d.w 3 (k h)))

def startScale : Scale O := ⟨(δ (k h))⁻¹,c.e,d.w*z.w,p.small⟩

theorem start :
    Seed h (startScale h p c d z) (residue O c.U) (residue O c.V)
      (residue O z.T) (residue O z.w * residue O d.T) := by
  obtain ⟨a,b,g,l,v,t⟩ := coordinates h
  let ε := (δ (k h))⁻¹
  let W := d.w*z.w
  have one : ε * δ (k h) = 1 := inv_mul_cancel₀ p.nonzero
  have u : (c.U:K) = (c.e:K)*(ε^2*δ (δ (k h))) := c.first
  have y : (c.V:K) = (c.e:K)*(ε^2*δ (δ (j h))) := c.second
  have i : (z.T:K) = (z.w:K)*(ε^3 * (c.e:K)^2 * (d.w:K) * δ (δ (δ (k h)))) := by
    rw [z.scaled]
    simp only [scaledJet,show 3-1=2 from rfl,show 2/2=1 from rfl,pow_one]
    rfl
  have w : (W:K) = (d.w:K)*(z.w:K) := rfl
  have q : (d.T:K) = (d.w:K)*((c.e:K)^2 * (ε^3 * δ (δ (δ (j h))))) := d.scaled
  refine ⟨p.base,⟨_,a,?_,?_⟩,⟨_,b,?_,?_⟩,⟨_,g,?_,?_⟩,⟨_,l,?_,?_⟩,⟨_,v,?_,?_⟩,⟨_,t,?_,?_⟩⟩
  all_goals simp only [startScale,pow_zero,one_mul,mul_one,pow_one,
    show 0+1=1 from rfl,show 1+1=2 from rfl,show 2+1=3 from rfl]
  · exact p.curv
  · change Reduces O (ε * (c.e:K) * (W:K) * δ (k h)) _
    rw [show ε * (c.e:K) * (W:K) * δ (k h) = (c.e:K) * (W:K) * (ε * δ (k h)) by ring,one,mul_one]
    exact (Reduces.self c.e).mul (Reduces.self W)
  · exact p.shear
  · simpa only [zero_mul] using ((p.small.mul (Reduces.self c.e)).mul (Reduces.self W)).mul p.rate
  · rw [show (δ (k h))⁻¹ * δ (k h) = 1 from one]
    exact Reduces.one O
  · convert (Reduces.self W).mul (Reduces.self c.U) using 1
    rw [u]
    unfold ε W
    ring
  · simpa only [zero_mul] using p.small.mul p.rate
  · convert (Reduces.self W).mul (Reduces.self c.V) using 1
    rw [y]
    unfold ε W
    ring
  · convert Reduces.self c.U using 1
    rw [u]
    unfold ε
    ring
  · convert Reduces.self z.T using 1
    rw [i,show ((d.w*z.w:O):K) = _ from w]
    unfold ε
    ring
  · convert Reduces.self c.V using 1
    rw [y]
    unfold ε
    ring
  · convert (Reduces.self z.w).mul (Reduces.self d.T) using 1
    rw [q,show ((d.w*z.w:O):K) = _ from w]
    unfold ε
    ring

end QSR.Integration.Ord.AxisField.Fast
