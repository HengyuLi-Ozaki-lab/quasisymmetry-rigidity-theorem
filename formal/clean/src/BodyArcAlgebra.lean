import BodyCore

/-! Differentiate the body-to-Frenet linear map in normalized time.
The two time-varying coefficients have rates y/x and M-2x². -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged

namespace AtPoint
variable (p : AtPoint)

def turnRate := p.σ * (p.t+p.c/p.x^2)

def dL (w dw : Triple) : Triple :=
  (dw.1,
    (dw.2.1*p.x-w.2.1*(p.y/p.x))/p.x^2,
    p.σ*(p.y/p.x*w.2.2+p.x*dw.2.2 -
      (((p.M-2*p.x^2)*w.2.1+p.y*dw.2.1)*(p.c*p.x)-
        p.y*w.2.1*(p.c*(p.y/p.x)))/(p.c*p.x)^2))

set_option maxHeartbeats 1200000 in
theorem conn_check (w dw : Triple) :
    ((p.dL w dw).1-p.x*(p.L w).2.1,
     (p.dL w dw).2.1+p.x*(p.L w).1-p.turnRate*(p.L w).2.2,
     (p.dL w dw).2.2+p.turnRate*(p.L w).2.1) = p.L (p.conn w dw) := by
  have hx := p.hx.ne'
  have hc := p.hc.ne'
  have M : p.M = (p.y^2+(p.x^2)^2+p.c^2)/p.x^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hx)).mpr
    linear_combination -p.conic
  simp only [dL,L,conn,turnRate,Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · field_simp
  · rcases sq_eq_one_iff.mp p.hs with e|e <;> rw [e] <;> field_simp <;> ring
  · rw [M]
    field_simp
    ring

theorem slot_normalize (w : Triple) (b : ℝ) (hb : b ≠ 0) :
    scale (1/b) (p.back (scale b (p.L w))) = w := by
  have hx := p.hx.ne'
  have hc := p.hc.ne'
  rcases w with ⟨t,u,v⟩
  simp only [scale,back,L,Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · field_simp
  · field_simp
  · rcases sq_eq_one_iff.mp p.hs with e|e <;> rw [e] <;> field_simp <;> ring

theorem slot_recover (w : Triple) (b : ℝ) (hb : b ≠ 0) :
    scale (b/p.f) (p.L (scale (p.f/b) (p.back w))) = w := by
  have hx := p.hx.ne'
  have hc := p.hc.ne'
  have hf := p.hf.ne'
  rcases w with ⟨t,u,v⟩
  simp only [scale,back,L,Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · field_simp; ring
  · field_simp; ring
  · rcases sq_eq_one_iff.mp p.hs with e|e <;> rw [e] <;> field_simp <;> ring

theorem weight_ne (i : ℕ) : p.ρ^i ≠ 0 := by
  have hs : p.σ ≠ 0 := fun h => by simpa [h] using p.hs
  exact pow_ne_zero _ (mul_ne_zero hs (pow_ne_zero 2 p.hf.ne'))

end AtPoint
end QSR.Integration.Ord.Lead.Perm.Body
