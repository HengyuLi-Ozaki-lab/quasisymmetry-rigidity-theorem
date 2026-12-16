import LiveSx

noncomputable section
namespace QSR.Integration.LiveSx
open QSR.Target QSR.LocalJet
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar}

structure Rings (m : Mark Ω B Ψ) (r : Remaining) (C : ℝ) where
  A : Subring (m.interval → ℝ)
  R : Subring (m.interval → ℝ)
  sub : R ≤ A
  const (x : ℝ) : (fun _ => x) ∈ R
  kA : (m.params r).k ∈ A
  invR : ((m.params r).k)⁻¹ ∈ R
  wR : (fun s => m.a*(m.params r).S s) ∈ R
  out (n : ℕ) : (m.params r).k^(n+1) ∉ R
  dA : ∀ {f}, f∈A → (m.params r).D f∈A
  dR : ∀ {f}, f∈R → (m.params r).D f∈R
  dc (x : ℝ) : (m.params r).D (fun _ => x) = 0
  add : ∀ {f g}, f∈A → g∈A → (m.params r).D (f+g) = (m.params r).D f+(m.params r).D g
  mul : ∀ {f g}, f∈A → g∈A → (m.params r).D (f*g) = (m.params r).D f*g+f*(m.params r).D g
  dk : (m.params r).D (m.params r).k = (m.params r).k*(fun s => m.a*(m.params r).S s)/2
  dw : (m.params r).D (fun s => m.a*(m.params r).S s) =
    (fun _ => m.a^2)*((m.params r).k)⁻¹^4-(fun _ => C/2)*((m.params r).k)⁻¹^2
  tau : (m.params r).τ =
    (fun _ => m.lam/2-C/(4*m.a))-(fun _ => m.a/2)*((m.params r).k)⁻¹^2
  w2 : (fun s => m.a*(m.params r).S s)^2 =
    -(fun _ => m.a*m.b)+(fun _ => C)*((m.params r).k)⁻¹^2-(fun _ => m.a^2)*((m.params r).k)⁻¹^4

end QSR.Integration.LiveSx
