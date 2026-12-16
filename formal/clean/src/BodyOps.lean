import BodyCore

/-! The angular generator in the scaled labels, together with the two distinct
derivative weights. The index i always counts powers of the second label. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.AtPoint
open QSR.Projection.Gauged
variable (p : AtPoint) (a b : ℝ)

private theorem mul_L (r s : ℝ) (w : Triple) :
    scale r (p.L (scale s w)) = scale (r*s) (p.L w) := by
  simp only [scale,L,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem lift_add (F G : Jets) :
    p.lift a (F + G) = p.lift a F + p.lift a G := by
  funext n i
  simp only [lift,Pi.add_apply,L,scale,Prod.fst_add,Prod.snd_add]
  ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

theorem lift_sub (F G : Jets) :
    p.lift a (F - G) = p.lift a F - p.lift a G := by
  funext n i
  simp only [lift,Pi.sub_apply,L,scale,Prod.fst_sub,Prod.snd_sub]
  ext <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> ring

private theorem nested (r s : ℝ) (w : Triple) :
    scale r (scale s w) = scale (r*s) w := by
  simp only [scale,mul_assoc]

theorem DX (F : Jets) : dX (p.lift a F) = p.lift a (dX F) := by
  funext n i
  unfold dX lift
  rw [nested,p.mul_L,mul_comm ((n:ℝ)+1-i)]

theorem DY (F : Jets) : dY (p.lift a F) = p.lift (a*p.ρ) (dY F) := by
  funext n i
  unfold dY lift
  rw [nested,p.mul_L,pow_succ]
  congr 1
  ring

theorem radial_lift (F : Jets) : radial (p.lift a F) = p.lift a (radial F) := by
  funext n i
  unfold radial lift
  rw [nested,p.mul_L,mul_comm (n:ℝ)]

private theorem difference (r : ℝ) (w z : Triple) :
    scale r (p.L (w-z)) = scale r (p.L w) - scale r (p.L z) := by
  ext <;> simp only [scale,L,Prod.fst_sub,Prod.snd_sub] <;> ring

theorem spin_lift {ι : Type*} (q : Params ℝ ι)
    (ha : q.a / p.f = -p.c * p.ρ) (hb : q.b * p.ρ / p.f = -1/p.c) (F : Jets) :
    jterm q (p.lift (1/p.f) F) = p.lift 1 (p.spin F) := by
  funext n i
  unfold jterm lift spin
  rw [nested,p.difference,p.mul_L]
  congr 1
  · rw [← hb,pow_succ]
    congr 1
    ring
  · split
    · simp [L,scale]
    · rw [nested,p.mul_L]
      congr 1
      cases i with
      | zero => contradiction
      | succ j =>
        simp only [Nat.succ_sub_one,pow_succ]
        calc
          _ = q.a / p.f * ((n:ℝ)+1-↑(j+1)) * p.ρ^j := by ring
          _ = _ := by rw [ha]; ring

theorem conv_weight (F G : Form) :
    conv (· * ·) (p.weight a F) (p.weight b G) =
      p.weight (a*b) (conv (· * ·) F G) := by
  funext n i
  simp only [conv,weight,Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun j hj => ?_
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have eq : p.ρ^j * p.ρ^(i-j) = p.ρ^i := by rw [← pow_add,Nat.add_sub_of_le le]
  calc
    _ = a*b*(p.ρ^j*p.ρ^(i-j))*(F h j * G (n-h) (i-j)) := by ring
    _ = _ := by rw [eq]

theorem weight_add (F G : Form) :
    p.weight a (F+G) = p.weight a F + p.weight a G := by
  funext n i
  simp [weight,mul_add]

theorem weight_sub (F G : Form) :
    p.weight a (F-G) = p.weight a F - p.weight a G := by
  funext n i
  simp [weight,mul_sub]

end QSR.Integration.Ord.Lead.Perm.Body.AtPoint
