import BodyQuadRaw

/-! The order-two displacement in body coordinates.
U and V refer to the two normal components in the body metric.
The six scalar inputs are pressure, shape, energy, twist and conic coordinates. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet QSR.Projection.Gauged

def normal00 (p c M t X : ℝ) := (p-1+t/c+t^2*(M-X)/c^2)/2

def quad₀ (p c M t X Y : ℝ) : Triple :=
  (0,normal00 p c M t X,Y*(2*normal00 p c M t X+p+t/c)/(2*c*X))
def quad₁ (p c M t X Y : ℝ) : Triple :=
  (0,-t^2*Y/c,-2*normal00 p c M t X)
def quad₂ (p c _M t X Y : ℝ) : Triple :=
  (0,(c^2*(p-2)+c*t+t^2*X)/2,t^2*Y/(2*c))

def frameBack (k d f σ c : ℝ) (i : ℕ) (w : Triple) : Triple :=
  scale (f/(σ*f^2)^i) (w.1,k/f*w.2.1,(σ*w.2.2+(k*d/f^3)*w.2.1/c)/(k/f))

set_option maxHeartbeats 2400000 in
theorem quad_scale (r : Coeff) (k d f σ : ℝ)
    (ha : r.a ≠ 0) (hk : k ≠ 0) (hf : f ≠ 0) (hs : σ^2 = 1)
    (hf2 : f^2 = r.a*r.b) (p2 : r.b*r.p 2 = r.a*(r.p 0-2)) :
    let c := -(σ*r.a/f^3)
    let M := en r k d/f^4
    let t := σ*r.l/(2*f)
    let X := k^2/f^2
    let Y := k*d/f^3
    frameBack k d f σ c 0 (rawQuad0 r k d) = quad₀ (r.p 0) c M t X Y ∧
    frameBack k d f σ c 1 (rawQuad1 r k d) = quad₁ (r.p 0) c M t X Y ∧
    frameBack k d f σ c 2 (rawQuad2 r k d) = quad₂ (r.p 0) c M t X Y := by
  have hb : r.b = f^2/r.a := by rw [hf2,mul_div_cancel_left₀ _ ha]
  have hp : r.p 2 = r.a^2*(r.p 0-2)/f^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hf)).mpr
    rw [hf2]
    linear_combination r.a*p2
  simp only [frameBack,rawQuad0,rawQuad1,rawQuad2,quad₀,quad₁,quad₂,scale,normal00,en,
    hb,hp,mul_zero,Prod.mk.injEq,true_and]
  rcases sq_eq_one_iff.mp hs with h | h <;> rw [h] <;>
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> field_simp <;> ring

end QSR.Integration.Ord.Lead.Perm.Body
