import DiskPhase

/-! Smooth covector phase normalization through degree four. The curl
of the updated covector, not the unshifted curl, enters the target. -/
noncomputable section
namespace QSR.Integration.Phase
open QSR.Projection QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open Filter
open scoped ContDiff Topology

def radial (a b : Scalar) : Scalar := (fun z => z.1)*a + (fun z => z.2)*b
def rot (a b : Scalar) : Scalar := partialD (1,0) b + scaleF (-1) (partialD (0,1) a)
def xnew (a C f : Scalar) := a + C * partialD (1,0) f
def ynew (b C f : Scalar) := b + C * partialD (0,1) f

variable {a b C f g : Scalar}

theorem rot_change (sa : smooth a) (sb : smooth b) (sc : smooth C) (sf : smooth f) :
    rot (xnew a C f) (ynew b C f) =ᶠ[𝓝 0] rot a b +
      ((partialD (1,0) C) * partialD (0,1) f +
        scaleF (-1) ((partialD (0,1) C) * partialD (1,0) f)) := by
  filter_upwards [D_add sb (sc.prod (sf.D (0,1))) (1,0),
    D_add sa (sc.prod (sf.D (1,0))) (0,1),
    D_mul sc (sf.D (0,1)) (1,0), D_mul sc (sf.D (1,0)) (0,1),
    D_comm sf (1,0) (0,1)] with z hx hy hxy hyx mix
  simp only [rot,xnew,ynew,scaleF,Pi.add_apply,Pi.mul_apply,hx,hy,hxy,hyx,mix]
  ring

theorem product_lag (sa : smooth a) (sf : smooth f) (sg : smooth g) (zero : a 0 = 0)
    (low : Agree 1 (coeff f) (coeff g)) :
    Agree 2 (coeff (a*f)) (coeff (a*g)) := by
  rw [Taylor.mul sa sf,Taylor.mul sa sg]
  intro n hn i
  unfold conv
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases nz : j = 0
  · subst j
    cases k with
    | zero => simp only [Taylor.origin,zero,zero_mul]
    | succ k => simp only [Taylor.support a (by omega : 0 < k+1),zero_mul]
  rw [low (n-j) (by omega) (i-k)]

theorem rot_lag (sa : smooth a) (sb : smooth b) (sC : smooth C)
    (zx : partialD (1,0) C 0=0) (zy : partialD (0,1) C 0=0)
    (sf : smooth f) (sg : smooth g) (low : Agree 2 (coeff f) (coeff g)) :
    Agree 2 (coeff (rot (xnew a C f) (ynew b C f)))
      (coeff (rot (xnew a C g) (ynew b C g))) := by
  have dx : Agree 1 (coeff (partialD (1,0) f)) (coeff (partialD (1,0) g)) := by
    intro n hn i
    rw [Taylor.deriv_X sf,Taylor.deriv_X sg,low (n+1) (by omega) i]
  have dy : Agree 1 (coeff (partialD (0,1) f)) (coeff (partialD (0,1) g)) := by
    intro n hn i
    rw [Taylor.deriv_Y sf,Taylor.deriv_Y sg,low (n+1) (by omega) (i+1)]
  have sx (q : Scalar) (h : smooth q) := (sC.D (1,0)).prod (h.D (0,1))
  have sy (q : Scalar) (h : smooth q) := (sC.D (0,1)).prod (h.D (1,0))
  have sr : smooth (rot a b) := (sb.D _).plus (ss (sa.D _) _)
  have cx := product_lag (sC.D _) (sf.D _) (sg.D _) zx dy
  have cy := product_lag (sC.D _) (sf.D _) (sg.D _) zy dx
  rw [Taylor.congr (rot_change sa sb sC sf),Taylor.congr (rot_change sa sb sC sg),
    Taylor.add sr ((sx f sf).plus (ss (sy f sf) _)),Taylor.add sr ((sx g sg).plus (ss (sy g sg) _)),
    Taylor.add (sx f sf) (ss (sy f sf) _),Taylor.add (sx g sg) (ss (sy g sg) _),
    sc (sy f sf),sc (sy g sg)]
  intro n hn i
  simp only [Pi.add_apply,cx n hn i,cy n hn i]

theorem radial_low (sa : smooth a) (sb : smooth b) (za : a 0 = 0) (zb : b 0 = 0) :
    Agree 1 (coeff (radial a b)) 0 := by
  unfold radial
  rw [Taylor.add (smooth_X.prod sa) (smooth_Y.prod sb),Taylor.mul smooth_X sa,
    Taylor.mul smooth_Y sb,Taylor.X,Taylor.Y]
  intro n hn i
  by_cases hi : i ≤ n
  · interval_cases n <;> interval_cases i <;>
      simp [conv,term,Finset.sum_range_succ,Taylor.origin,za,zb,
        Taylor.support a (by decide : 0<1),Taylor.support b (by decide : 0<1)]
  · have z := Taylor.support (radial a b) (Nat.lt_of_not_ge hi)
    unfold radial at z
    rw [Taylor.add (smooth_X.prod sa) (smooth_Y.prod sb),Taylor.mul smooth_X sa,
      Taylor.mul smooth_Y sb,Taylor.X,Taylor.Y] at z
    exact z

theorem normalize (K : ℝ) (sa : smooth a) (sb : smooth b) (sC : smooth C)
    (za : a 0 = 0) (zb : b 0 = 0) (unit : C 0 ≠ 0)
    (zx : partialD (1,0) C 0=0) (zy : partialD (0,1) C 0=0) :
    ∃ f : Scalar, smooth f ∧ Agree 1 (coeff f) 0 ∧
      Agree 4 (coeff (radial (xnew a C f) (ynew b C f)))
        (Moving.radialCurl K (coeff (rot (xnew a C f) (ynew b C f)))) := by
  have sr : smooth (radial a b) := (smooth_X.prod sa).plus (smooth_Y.prod sb)
  obtain ⟨f,sf,vf,sol⟩ := solve K _ _ sr sC unit (radial_low sa sb za zb)
    (fun f => coeff (rot (xnew a C f) (ynew b C f)))
    (fun _ _ s t _ _ low => rot_lag sa sb sC zx zy s t low)
  have eq : radial (xnew a C f) (ynew b C f) = radial a b + C * E f := by
    funext z
    simp only [radial,xnew,ynew,E,Pi.add_apply,Pi.mul_apply]
    ring
  exact ⟨f,sf,vf,eq.symm ▸ sol⟩

end QSR.Integration.Phase
