import LeadThird

/-! Remove the fifth derivative from the actual cubic obstruction. -/
noncomputable section
namespace QSR.Integration.Ord.Lead
set_option maxHeartbeats 1500000
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open scoped ContDiff

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

def center (s : ℝ) : m.interval := ⟨s,by simp [Mark.interval,h.full]⟩

def sample (w : m.interval → ℝ) (s : ℝ) := w (center h s)

theorem center_rate (q : m.interval → ℝ) (s : ℝ) :
    m.D q (center h s) = deriv (sample h q) s := by
  exact m.D_restrict (sample h q) (center h s)

def Regular : Prop :=
  let p := tri m r
  Differentiable ℝ (sample h (p.t 1)) ∧
  Differentiable ℝ (sample h (p.t 2)) ∧
  Differentiable ℝ (sample h (p.t 3)) ∧
  Differentiable ℝ (sample h (p.v 1)) ∧
  Differentiable ℝ (sample h (p.u 3)) ∧
  Differentiable ℝ (sample h (p.v 2))

variable (sm : Regular h r) (s : ℝ)
include sm

theorem rateG :
    let p := tri m r
    let y := low m s
    let z := center h s
    HasDerivAt (sample h (G m r)) (dwCoeff (k y) (j y) (d y) (e y)
      (p.t 1 z) (p.t 2 z) (p.t 3 z) +
      cov (k y) (j y) (m.D (p.t 1) z) (m.D (p.t 2) z) (m.D (p.t 3) z)) s := by
  obtain ⟨a,b,c,_,_,_⟩ := sm
  have hk : k (low m s) ≠ 0 := (Pivot.positive h s).ne'
  obtain ⟨K,J,_,_⟩ := components h s
  have k2 := K.pow 2
  have g1 := k2.neg.mul (a s).hasDerivAt
  have g2 := ((k2.const_mul 2).mul J).mul (b s).hasDerivAt
  have g3 := (((hasDerivAt_const s (3:ℝ)).div k2 (pow_ne_zero 2 hk)).add
    ((k2.const_mul 3).mul (J.pow 2))).mul (c s).hasDerivAt
  dsimp only
  rw [center_rate,center_rate,center_rate]
  refine ((g1.add g2).sub g3).congr_deriv ?_
  norm_num [dwCoeff,cov]
  field_simp
  ring!

theorem rateW :
    let p := tri m r
    let y := low m s
    let z := center h s
    HasDerivAt (sample h (wThird m r)) (dwPos (k y) (j y) (d y) (e y)
      (p.v 1 z) (p.u 3 z) (p.v 2 z) +
      (k y*m.D (p.v 1) z-3/k y*m.D (p.u 3) z-3*k y*j y*m.D (p.v 2) z)) s := by
  obtain ⟨_,_,_,a,b,c⟩ := sm
  have hk : k (low m s) ≠ 0 := (Pivot.positive h s).ne'
  obtain ⟨K,J,_,_⟩ := components h s
  have g1 := K.mul (a s).hasDerivAt
  have g2 := ((hasDerivAt_const s (3:ℝ)).div K hk).mul (b s).hasDerivAt
  have g3 := ((K.const_mul 3).mul J).mul (c s).hasDerivAt
  dsimp only
  rw [center_rate,center_rate,center_rate]
  refine ((g1.sub g2).sub g3).congr_deriv ?_
  norm_num [dwPos]
  field_simp
  ring!

theorem w_split :
    sample h (wThird m r) s =
      deriv (sample h (G m r)) s + sample h (gLower m r) s := by
  have hg := (rateG h r sm s).deriv
  have w := projection_w m r (center h s)
  dsimp only [sample,gLower] at w hg ⊢
  rw [w,hg]
  ring!

theorem y_split :
    Y m r s =
      deriv (sample h (wThird m r)) s + sample h (yLower m r) s := by
  have hg := (rateW h r sm s).deriv
  have w := projection_Y m r (center h s)
  dsimp only [sample,yLower] at w hg ⊢
  rw [hg]
  change Y m r (center h s).val = _
  rw [w]
  ring!

def correctedW (s : ℝ) :=
  let y := low m s
  deriv (baseG (par m r) ∘ low m) s + k y*d y*R m r s/3 +
    sample h (gLower m r) s

theorem correct_W (choice : SecondModel) :
    correctedW h r s = sample h (wThird m r) s -
      k (low m s)^2 * deriv (R m r) s / 6 := by
  have eq : baseG (par m r) ∘ low m = fun t => sample h (G m r) t -
      k (low m t)^2 * R m r t / 6 := funext fun t => (contraction r h (center h t)).symm
  have dR := first_rate choice r h s
  have k₁ := (components h s).1
  have z := (rateG h r sm s).sub (((k₁.pow 2).mul dR).div_const 6)
  unfold correctedW
  rw [eq,z.deriv,w_split h r sm s,dR.deriv,(rateG h r sm s).deriv]
  norm_num
  ring

def noFifth (s : ℝ) :=
  let y := low m s
  deriv (correctedW h r) s + k y*d y*deriv (R m r) s/3 +
    sample h (yLower m r) s

theorem reduction (choice : SecondModel) :
    H m r s = noFifth h r s := by
  have eq := funext (fun t => correct_W h r sm t choice)
  have dR := second_rate choice r h s
  have k₁ := (components h s).1
  have z := (rateW h r sm s).sub (((k₁.pow 2).mul dR).div_const 6)
  unfold H noFifth
  rw [eq,z.deriv,y_split h r sm s,dR.deriv,(rateW h r sm s).deriv]
  change _ - k (low m s)^2 * _ / 6 = _
  norm_num
  ring

end QSR.Integration.Ord.Lead
