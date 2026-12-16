import StepLift
import StepRadial
import StepCurl

/-! The extension is a function of the strict lower jet alone. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged

structure Jets3 where
  pos : ℝ → Jets
  vel : ℝ → Jets
  mag : ℝ → Jets

def extend (k : ℕ) (p : ℝ → AtPoint) (w : Data) (F V B : ℝ → Jets) : Jets3 :=
  let T := top k p w F V B
  let H := fun s => lift k (F s) (T s)
  let R := speed k p V T
  ⟨H,R,fun s => divide k (p s) w (B s) (H s) (R s)⟩

variable {k : ℕ} {p : ℝ → AtPoint} {w : Data} {F V B X W G : ℝ → Jets}

theorem clip_ext (h : ∀ s n, n ≤ k+1 → ∀ j, F s n j = X s n j) (s : ℝ) :
    clip k (F s) = clip k (X s) := by
  funext n j
  unfold clip
  split
  · exact h s n (by omega) j
  · rfl

theorem extend_ext (p : ℝ → AtPoint) (w : Data)
    (hf : ∀ s n, n ≤ k+1 → ∀ j, F s n j = X s n j)
    (hv : ∀ s n, n ≤ k+1 → ∀ j, V s n j = W s n j)
    (hb : ∀ s n, n ≤ k+1 → ∀ j, B s n j = G s n j) :
    extend k p w F V B = extend k p w X W G := by
  have f := clip_ext hf
  have v := clip_ext hv
  have b := clip_ext hb
  have f' (s : ℝ) (T : ℕ → Triple) : lift k (F s) T = lift k (X s) T := by
    funext n i
    simp only [lift,f]
  have v' (T : ℝ → ℕ → Triple) : speed k p V T = speed k p W T := by
    funext s n i
    simp only [speed,lift,v]
  have b' (s : ℝ) (T : ℕ → Triple) : lift k (B s) T = lift k (G s) T := by
    funext n i
    simp only [lift,b]
  have t : tOnly k p w F V = tOnly k p w X W := by
    funext s i
    simp only [tOnly,tan,f,v]
  have u : first k p w F V = first k p w X W := by
    funext s i
    simp only [first,t,v',f']
  have r : tu k p w F V = tu k p w X W := by
    funext s i
    simp only [tu,u,tan,f,v]
  have z : side k p w F V = side k p w X W := by
    funext s i
    simp only [side,r,f',v]
  have q : exceptZero k p w F V = exceptZero k p w X W := by
    funext s i
    simp only [exceptZero,z,u,tan,f,v]
  have a : last k p w F V B = last k p w X W G := by
    funext s
    simp only [last,q,divide,v',f',b',b]
  have h : top k p w F V B = top k p w X W G := by
    funext s i
    simp only [top,a,z,u,tan,f,v]
  simp only [extend,h,divide,v',f',b',b]

theorem uniqueness (a : Trial k p w F V B) (b : Trial k p w X W G)
    (low : ∀ s n, n ≤ k+1 → ∀ j, F s n j = X s n j) :
    (∀ s n, n ≤ k+2 → ∀ j, F s n j = X s n j ∧ V s n j = W s n j ∧ B s n j = G s n j) ∧
    ∀ s j, curl k (p s) (F s) (B s) j = curl k (p s) (X s) (G s) j := by
  obtain ⟨v,t,u,z⟩ := compare_low a b low
  exact ⟨compare_top a b low v t u z,compare_last a b low v t u z⟩

end QSR.Integration.Ord.Lead.Perm.Body.Step
