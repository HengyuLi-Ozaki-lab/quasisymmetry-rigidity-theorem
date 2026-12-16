import BodyBalance

/-! A proposed solution through degree three. Only the mixed curl slot is fixed.
The other two slots are the two tests to be recovered. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Projection.Gauged

def curl (p : AtPoint) (F B : Jets) (j : ℕ) :=
  conv p.metric (dX B) (dY F) 2 j - conv p.metric (dY B) (dX F) 2 j

def eT : Triple := (1,0,0)
def eU : Triple := (0,1,0)
def eV : Triple := (0,0,1)

structure Test (p : AtPoint) (w : Params ℝ ℝ) (l : Fin 5 → ℝ) (F V B : Jets) : Prop where
  origin : ∀ j, F 0 j = 0
  left : F 1 0 = eU
  right : F 1 1 = eV
  base : V 0 0 = eT
  outF : ∀ n, n ≤ 3 → ∀ j, n < j → F n j = 0
  outV : ∀ n, n ≤ 3 → ∀ j, n < j → V n j = 0
  outB : ∀ n, n ≤ 3 → ∀ j, n < j → B n j = 0
  field : ∀ n, n ≤ 3 → ∀ j, j ≤ n → conv scale (mass w l) B n j = num p w l F V n j
  radialEq : ∀ j, j ≤ 3 →
    conv p.metric (num p w l F V) (radial F) 3 j =
    conv (· * ·) (mass w l) (radialTarget w) 3 j
  pairEq : ∀ j, j ≤ 3 →
    conv p.metric (num p w l F V) V 3 j =
    conv (· * ·) (mass w l) (strengthPair w) 3 j
  volumeEq : ∀ j, j ≤ 2 →
    conv dot V (conv cross (dX F) (dY F)) 2 j = mass w l 2 j
  mixed : curl p F B 1 = curlTarget w 2 1

structure Trial (p : ℝ → AtPoint) (w : Params ℝ ℝ) (l : Fin 5 → ℝ)
    (F V B : ℝ → Jets) : Prop where
  test : ∀ s, Test (p s) w l (F s) (V s) (B s)
  diff : ∀ s n, 1 ≤ n → n ≤ 3 → ∀ j,
    DifferentiableAt ℝ (fun t => F t n j) s
  vel : ∀ s n, 1 ≤ n → n ≤ 3 → ∀ j,
    V s n j = (p s).conn (F s n j) (deriv (fun t => F t n j) s)

end QSR.Integration.Ord.Lead.Perm.Body
