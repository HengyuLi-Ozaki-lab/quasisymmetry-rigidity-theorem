import Seed50

/-! Supply coordinates up to the auxiliary chart for the fourth pair. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable (h : Ready u m) {O : ValuationSubring K} (p : FirstCenter h O)
  (c : FastChart O (fastU h) (fastV h)) (d : JerkChart O ((c.e:K)^2*fastT h))

def jetScale : Scale O := ⟨(δ (k h))⁻¹,c.e,d.w,p.small⟩

theorem second_start {I : ResidueField O} (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I)
    (b : FastChart O (scaledJet h c.e d.w 4 (k h)) (scaledJet h c.e d.w 4 (j h))) :
    SecondSeed h (jetScale h p c d) b.e (residue O c.U) (residue O c.V) I
      (residue O d.T) (residue O b.U) (residue O b.V) := by
  obtain ⟨a,g,q,l,v,t⟩ := coordinates h
  let ε := (δ (k h))⁻¹
  have one : ε * δ (k h) = 1 := inv_mul_cancel₀ p.nonzero
  have u : Reduces O (ε^2*(c.e:K)*δ (δ (k h))) (residue O c.U) := by
    refine ⟨c.U,?_,rfl⟩
    rw [c.first]
    change (c.e:K) * (ε^2*δ (δ (k h))) = _
    ring
  have y : Reduces O (ε^2*(c.e:K)*δ (δ (j h))) (residue O c.V) := by
    refine ⟨c.V,?_,rfl⟩
    rw [c.second]
    change (c.e:K) * (ε^2*δ (δ (j h))) = _
    ring
  have i : Reduces O (ε^3*(c.e:K)^2*(d.w:K)*δ (δ (δ (k h)))) I := by
    simp only [scaledJet,show 3-1=2 from rfl,show 2/2=1 from rfl,pow_one] at hi
    exact hi
  have j : Reduces O (ε^3*(c.e:K)^2*(d.w:K)*δ (δ (δ (j h)))) (residue O d.T) := by
    refine ⟨d.T,?_,rfl⟩
    rw [d.scaled]
    change (d.w:K) * ((c.e:K)^2 * (ε^3 * δ (δ (δ (j h))))) = _
    ring
  have lift4 {x : K} {z : O} (eq : (z:K) = (b.e:K) * scaledJet h c.e d.w 4 x) :
      Reduces O (ε^4*(c.e:K)^3*(d.w:K)*(b.e:K)*δ (δ (δ (δ x)))) (residue O z) := by
    refine ⟨z,?_,rfl⟩
    rw [eq]
    simp only [scaledJet,show 4-1=3 from rfl,show 3/2=1 from rfl,pow_one]
    change (b.e:K)*(ε^4*(c.e:K)^3*(d.w:K)*δ (δ (δ (δ x)))) = _
    ring
  have ew := ((Reduces.self b.e).mul (Reduces.self d.w)).mul (Reduces.self c.e)
  refine ⟨p.base,⟨_,a,?_,?_,?_⟩,⟨_,g,?_,?_,?_⟩,⟨_,q,?_,?_,?_⟩,
    ⟨_,l,?_,?_,?_⟩,⟨_,v,?_,?_,?_⟩,⟨_,t,?_,?_,?_⟩⟩
  all_goals simp only [jetScale,pow_zero,one_mul,mul_one,pow_one,
    show 0+1=1 from rfl,show 1+1=2 from rfl,show 2+1=3 from rfl,
    show 0+2=2 from rfl,show 1+2=3 from rfl,show 2+2=4 from rfl]
  · exact p.curv
  · convert Reduces.self c.e using 1
    change ε * (c.e:K) * δ (k h) = _
    linear_combination (c.e:K)*one
  · convert ew.mul u using 1; unfold ε; ring
  · exact p.shear
  · simpa only [zero_mul] using (p.small.mul (Reduces.self c.e)).mul p.rate
  · convert ew.mul y using 1; unfold ε; ring
  · rw [show (δ (k h))⁻¹ * δ (k h) = 1 from one]
    exact Reduces.one _
  · exact u
  · convert (Reduces.self b.e).mul i using 1; unfold ε; ring
  · simpa only [zero_mul] using p.small.mul p.rate
  · exact y
  · convert (Reduces.self b.e).mul j using 1; unfold ε; ring
  · exact u
  · exact i
  · exact lift4 b.first
  · exact y
  · exact j
  · exact lift4 b.second

end QSR.Integration.Ord.AxisField.Fast
