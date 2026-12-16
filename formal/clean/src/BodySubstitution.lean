import BodyCurl
import BodyTrialPos
import BodyMixed
import BodyCompare

/-! Substitution of the explicit cubic candidate. The remaining premise
consists solely of pointwise algebraic identities for the given coefficient
tables. No differential or uniqueness assumption on a trial is needed. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet QSR.Projection.Gauged

def TrialIdentities : Prop :=
  ∀ (p : AtPoint) (q : Cubic.Params) (w : Params ℝ ℝ) (l : Fin 5 → ℝ),
    Data3 p q w →
    let X := trialF p.c p.M p.t q (p.x^2) p.y
    let D := trialD p.c p.M p.t q (p.x^2) p.y
    (∀ j, j ≤ 3 → rad3 p w l X D j = 0) ∧
    (∀ j, j ≤ 3 → pair3 p w l X D j = 0) ∧
    (∀ j, j ≤ 2 → vol3 p w l X D j = 0) ∧
    curl3 p w l X D 1 = 0 ∧
    curl3 p w l X D 0 = Cubic.rx p.c p.M p.t q (p.x^2) p.y ∧
    curl3 p w l X D 2 = Cubic.ry p.c p.M p.t q (p.x^2) p.y

set_option maxHeartbeats 1800000

theorem candidate_test (test : TrialIdentities) (p : AtPoint) (q : Cubic.Params)
    (w : Params ℝ ℝ) (l : Fin 5 → ℝ) (data : Data3 p q w) :
    let X := trialF p.c p.M p.t q (p.x^2) p.y
    let D := trialD p.c p.M p.t q (p.x^2) p.y
    let W := flow3 p X D
    let H := field3 w (num p w l X W)
    Test p w l X W H ∧
    curl3 p w l X D 0 = Cubic.rx p.c p.M p.t q (p.x^2) p.y ∧
    curl3 p w l X D 2 = Cubic.ry p.c p.M p.t q (p.x^2) p.y := by
  intro X D W H
  obtain ⟨hr,hp,hv,hm,hx,hy⟩ := test p q w l data
  have ofx (n : ℕ) (_ : n ≤ 3) (j : ℕ) (hj : n < j) : X n j = 0 :=
    trial_outF _ _ _ _ _ _ n j hj
  have ov (n : ℕ) (hn : n ≤ 3) (j : ℕ) (hj : n < j) : W n j = 0 := by
    have od : D n j = 0 := trial_outD _ _ _ _ _ _ n j hj
    by_cases z : n = 0
    · simp only [W,flow3,if_pos z,if_neg (show j ≠ 0 by omega)]
    · simp [W,flow3,z,ofx n hn j hj,od,AtPoint.conn]
  exact ⟨⟨fun _ => rfl,rfl,rfl,rfl,ofx,ov,field3_num_support p w l X W ofx ov,
    fun n hn j _ => field3_eq w l _ n hn j,
    fun j hj => sub_eq_zero.mp (hr j hj),
    fun j hj => sub_eq_zero.mp (hp j hj),
    fun j hj => sub_eq_zero.mp (hv j hj),sub_eq_zero.mp hm⟩,hx,hy⟩

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {pin : Pivot.PinneyCase m} {r : Remaining}
    {l : Fin 5 → ℝ} {F V G : ℝ → Jets}

theorem candidate_low (a : Measured h pin r l F V G) (s : ℝ) (n : ℕ) (hn : n ≤ 2) (j : ℕ) :
    F s n j = trialF (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (profile m r)
      (Pivot.X m s) (Pivot.Y m s) n j := by
  interval_cases n
  · exact a.origin s j
  · match j with
    | 0 => exact a.left s
    | 1 => exact a.right s
    | i+2 => exact a.pos s 1 (i+2) (by omega)
  · rw [a.quadratic]
    match j with
    | 0 | 1 | 2 | _+3 => rfl

theorem vanish_of_check (a : Measured h pin r l F V G) (e : Normal m r)
    (test : TrialIdentities) : Cubic.Vanish m (profile m r) := by
  let q := profile m r
  let c := Pivot.c m
  let M := Pivot.M m
  let t := Pivot.t₀ m
  let w := normalized m r
  let p := atTime h pin
  let X := fun s => trialF c M t q (Pivot.X m s) (Pivot.Y m s)
  let D := fun s => trialD c M t q (Pivot.X m s) (Pivot.Y m s)
  let W := fun s => flow3 (p s) (X s) (D s)
  let H := fun s => field3 w (num (p s) w l (X s) (W s))
  have info (s : ℝ) :
      Test (p s) w l (X s) (W s) (H s) ∧
      curl3 (p s) w l (X s) (D s) 0 = Cubic.rx c M t q (Pivot.X m s) (Pivot.Y m s) ∧
      curl3 (p s) w l (X s) (D s) 2 = Cubic.ry c M t q (Pivot.X m s) (Pivot.Y m s) := by
    have z := candidate_test test (p s) q w l (data3 h pin r e s)
    have x : (p s).x^2 = Pivot.X m s := by simp only [p,atTime,div_pow,Pivot.X,Pivot.U]
    rw [x] at z
    exact z
  have b : Trial p w l X W H := by
    refine ⟨fun s => (info s).1,fun s n _ _ j => (trial_rate pin q s n j).differentiableAt,?_⟩
    intro s n hn _ j
    have dr : deriv (fun z => X z n j) s = D s n j := (trial_rate pin q s n j).deriv
    rw [dr]
    exact if_neg (show n ≠ 0 by omega)
  have eq : ∀ s n, n ≤ 2 → ∀ j, F s n j = X s n j := candidate_low a
  obtain ⟨vl,ht,hu,tail⟩ := compare_low a.trial b eq
  have compare := compare_last a.trial b eq vl ht hu tail
  intro s
  have residual (j : ℕ) (hj : j ≤ 2) : curl3 (p s) w l (X s) (D s) j = 0 := by
    change curl (p s) (X s) (H s) j - curlTarget w 2 j = 0
    exact sub_eq_zero.mpr <| (compare s j).symm.trans ((a.laws s).curlEq 2
      (by decide) (by decide) j hj)
  exact ⟨(info s).2.2.symm.trans (residual 2 le_rfl),
    (info s).2.1.symm.trans (residual 0 (by decide))⟩

end QSR.Integration.Ord.Lead.Perm.Body
