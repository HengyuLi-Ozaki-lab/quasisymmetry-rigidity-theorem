import StepField

/-! Recovery of the next degree from strict lower jets. Each input is
truncated inside the formula that uses it. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged

def clip (k : ℕ) (F : Jets) : Jets := fun n j => if n < k+2 then F n j else 0

def lift (k : ℕ) (F : Jets) (top : ℕ → Triple) : Jets :=
  fun n j => if n = k+2 then (if j ≤ k+2 then top j else 0) else clip k F n j

def speed (k : ℕ) (p : ℝ → AtPoint) (V : ℝ → Jets) (P : ℝ → ℕ → Triple)
    (s : ℝ) : Jets :=
  lift k (V s) fun j => (p s).conn (P s j) (deriv (fun t => P t j) s)

def divide (k : ℕ) (p : AtPoint) (w : Data) (B F V : Jets) : Jets :=
  lift k B fun j => num p w F V (k+2) j - conv scale w.mass (clip k B) (k+2) j

def tan (k : ℕ) (p : AtPoint) (w : Data) (F V : Jets) (j : ℕ) :=
  (w.rad (k+2) j - conv p.metric (num p w (clip k F) (clip k V))
    (radial (clip k F)) (k+2) j) / ((k:ℝ)+2)

def tOnly (k : ℕ) (p : ℝ → AtPoint) (w : Data) (F V : ℝ → Jets) (s : ℝ) (j : ℕ) :
    Triple := (tan k (p s) w (F s) (V s) j,0,0)

def first (k : ℕ) (p : ℝ → AtPoint) (w : Data) (F V : ℝ → Jets) (s : ℝ) (j : ℕ) :=
  let P := tOnly k p w F V
  let H := lift k (F s) (P s)
  let R := speed k p V P s
  (conv (p s).metric (num (p s) w H R) R (k+2) j - w.pair (k+2) j)/2

def tu (k : ℕ) (p : ℝ → AtPoint) (w : Data) (F V : ℝ → Jets) (s : ℝ) (j : ℕ) :
    Triple := (tan k (p s) w (F s) (V s) j, first k p w F V s j, 0)

def side (k : ℕ) (p : ℝ → AtPoint) (w : Data) (F V : ℝ → Jets) (s : ℝ) (j : ℕ) :=
  let H := lift k (F s) (tu k p w F V s)
  (w.vol (k+1) j - conv dot (clip k (V s)) (conv cross (dX H) (dY H)) (k+1) j) /
    ((j:ℝ)+1)

def exceptZero (k : ℕ) (p : ℝ → AtPoint) (w : Data) (F V : ℝ → Jets)
    (s : ℝ) (j : ℕ) : Triple :=
  (tan k (p s) w (F s) (V s) j, first k p w F V s j,
   if j = 0 then 0 else side k p w F V s (j-1))

def last (k : ℕ) (p : ℝ → AtPoint) (w : Data) (F V B : ℝ → Jets) (s : ℝ) :=
  let P := exceptZero k p w F V
  let H := lift k (F s) (P s)
  let R := speed k p V P s
  let Y := divide k (p s) w (B s) H R
  (w.rot (k+1) 1 - curl k (p s) H Y 1) /
    (((k:ℝ)+2)*((k:ℝ)+1)*(p s).c*(p s).x^2)

def top (k : ℕ) (p : ℝ → AtPoint) (w : Data) (F V B : ℝ → Jets) (s : ℝ) (j : ℕ) :
    Triple :=
  (tan k (p s) w (F s) (V s) j, first k p w F V s j,
   if j = 0 then last k p w F V B s else side k p w F V s (j-1))

theorem clip_lo {k n : ℕ} (F : Jets) (hn : n < k+2) (j : ℕ) :
    clip k F n j = F n j := if_pos hn

theorem lift_lo {k n : ℕ} (F : Jets) (T : ℕ → Triple) (hn : n < k+2) (j : ℕ) :
    lift k F T n j = F n j := by simp [lift,clip,hn,hn.ne]

theorem lift_hi {k : ℕ} (F : Jets) (T : ℕ → Triple) {j : ℕ} (hj : j ≤ k+2) :
    lift k F T (k+2) j = T j := by simp [lift,hj]

end QSR.Integration.Ord.Lead.Perm.Body.Step
