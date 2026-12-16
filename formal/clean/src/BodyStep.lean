import BodyMeasured

/-! A single degree k+2 of the normalized equations. The two scalar series and
the prescribed right sides can be arbitrary, including all higher profiles.
The mixed curl has transverse degree k+1 and exactly one Y factor. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged

structure Data where
  mass : Form
  flux : Form
  mass_one : mass 0 0 = 1
  flux_one : flux 0 0 = 1
  mass_out : ∀ j, j ≠ 0 → mass 0 j = 0
  flux_out : ∀ j, j ≠ 0 → flux 0 j = 0
  rad : Form
  pair : Form
  vol : Form
  rot : Form

def num (p : AtPoint) (w : Data) (F V : Jets) :=
  conv scale w.flux V + p.spin F

def curl (k : ℕ) (p : AtPoint) (F B : Jets) (j : ℕ) :=
  conv p.metric (dX B) (dY F) (k+1) j - conv p.metric (dY B) (dX F) (k+1) j

structure Test (k : ℕ) (p : AtPoint) (w : Data) (F V B : Jets) : Prop where
  origin : ∀ j, F 0 j = 0
  left : F 1 0 = eU
  right : F 1 1 = eV
  base : V 0 0 = eT
  outF : ∀ n, n ≤ k+2 → ∀ j, n < j → F n j = 0
  outV : ∀ n, n ≤ k+2 → ∀ j, n < j → V n j = 0
  outB : ∀ n, n ≤ k+2 → ∀ j, n < j → B n j = 0
  field : ∀ n, n ≤ k+2 → ∀ j, j ≤ n → conv scale w.mass B n j = num p w F V n j
  radialEq : ∀ j, j ≤ k+2 → conv p.metric (num p w F V) (radial F) (k+2) j = w.rad (k+2) j
  pairEq : ∀ j, j ≤ k+2 → conv p.metric (num p w F V) V (k+2) j = w.pair (k+2) j
  volumeEq : ∀ j, j ≤ k+1 →
    conv dot V (conv cross (dX F) (dY F)) (k+1) j = w.vol (k+1) j
  mixed : curl k p F B 1 = w.rot (k+1) 1

structure Trial (k : ℕ) (p : ℝ → AtPoint) (w : Data) (F V B : ℝ → Jets) : Prop where
  test : ∀ s, Test k (p s) w (F s) (V s) (B s)
  diff : ∀ s n, 1 ≤ n → n ≤ k+2 → ∀ j, DifferentiableAt ℝ (fun t => F t n j) s
  vel : ∀ s n, 1 ≤ n → n ≤ k+2 → ∀ j,
    V s n j = (p s).conn (F s n j) (deriv (fun t => F t n j) s)

end QSR.Integration.Ord.Lead.Perm.Body.Step
