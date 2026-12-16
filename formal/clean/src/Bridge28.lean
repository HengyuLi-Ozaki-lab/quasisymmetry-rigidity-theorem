import Corrected

/-! Transport of individual coefficients into a field with one evaluation point. -/
noncomputable section
namespace QSR.Integration.Transport
open QSR.Projection QSR.Projection.Gauged
structure Bridge (ι L : Type) [Field L] where
  rel : (ι → ℝ) → L → Prop
  map : ℝ →+* L
  base : ∀ a, rel (fun _ => a) (map a)
  add : ∀ {f g x y}, rel f x → rel g y → rel (fun s => f s + g s) (x+y)
  sub : ∀ {f g x y}, rel f x → rel g y → rel (fun s => f s - g s) (x-y)
  mul : ∀ {f g x y}, rel f x → rel g y → rel (fun s => f s * g s) (x*y)
  neg : ∀ {f x}, rel f x → rel (fun s => -f s) (-x)
  div : ∀ {f g x y}, rel f x → rel g y → (∀ s, g s ≠ 0) → rel (fun s => f s / g s) (x/y)
  vanish : ∀ {f x}, rel f x → (∀ s, f s = 0) → x = 0

variable {ι L : Type} [Field L] (T : Bridge ι L)
namespace Bridge
def VecRel (p : ι → Vec ℝ) (q : Vec L) : Prop :=
  T.rel (fun s => (p s).1) q.1 ∧ T.rel (fun s => (p s).2.1) q.2.1 ∧
  T.rel (fun s => (p s).2.2) q.2.2

structure PosRel {d : ℕ} (p : Position ℝ ι d) (q : Position L Unit d) : Prop where
  t : ∀ i, T.rel (p.t i) (q.t i ())
  u : ∀ i, T.rel (p.u i) (q.u i ())
  h : T.rel p.h (q.h ())
  v : ∀ i, T.rel (p.v i) (q.v i ())

structure LowRel {d : ℕ} (p : Lower ℝ ι d) (q : Lower L Unit d) : Prop where
  rad : ∀ i, T.rel (p.rad i) (q.rad i ())
  lng : ∀ i, T.rel (p.lng i) (q.lng i ())
  vol : ∀ i, T.rel (p.vol i) (q.vol i ())
  rot : ∀ i, T.rel (p.rot i) (q.rot i ())

structure FrameRel (p : Frame ℝ ι) (q : Frame L Unit) : Prop where
  k : T.rel p.k (q.k ())
  S : T.rel p.S (q.S ())
  τ : T.rel p.τ (q.τ ())
  a : T.rel (fun _ => p.a) q.a
  b : T.rel (fun _ => p.b) q.b
  D : ∀ {f : ι → ℝ} {g : Unit → L}, T.rel f (g ()) → T.rel (p.D f) (q.D g ())
  BX : T.VecRel p.BX (q.BX ())
  BY : T.VecRel p.BY (q.BY ())
  ha : p.a ≠ 0
  hk : ∀ s, p.k s ≠ 0

structure Data (p : Params ℝ ι) (q : Params L Unit) : Prop where
  k : T.rel p.k (q.k ())
  S : T.rel p.S (q.S ())
  τ : T.rel p.τ (q.τ ())
  D : ∀ {f : ι → ℝ} {g : Unit → L}, T.rel f (g ()) → T.rel (p.D f) (q.D g ())
  a : T.rel (fun _ => p.a) q.a
  b : T.rel (fun _ => p.b) q.b
  lam : T.rel (fun _ => p.lam) q.lam
  K₀ : T.rel (fun _ => p.K₀) q.K₀
  C₂ : T.rel (fun _ => p.C₂) q.C₂
  n₂ : T.rel (fun _ => p.n₂) q.n₂
  p₂ : ∀ i, T.rel (fun _ => p.p₂ i) (q.p₂ i)
  m₂ : ∀ i, T.rel (fun _ => p.m₂ i) (q.m₂ i)
  f₃ : ∀ i, T.rel (fun _ => p.f₃ i) (q.f₃ i)
  m₃ : ∀ i, T.rel (fun _ => p.m₃ i) (q.m₃ i)
  f₄ : ∀ i, T.rel (fun _ => p.f₄ i) (q.f₄ i)
  ha : p.a ≠ 0
  hk : ∀ s, p.k s ≠ 0

theorem zero : T.rel (fun _ => 0) 0 := by simpa only [map_zero] using T.base 0
theorem one : T.rel (fun _ => 1) 1 := by simpa only [map_one] using T.base 1
theorem two : T.rel (fun _ => 2) 2 := by simpa only [map_ofNat] using T.base 2
theorem nat (n : ℕ) : T.rel (fun _ => n) n := by simpa only [map_natCast] using T.base n

theorem sum {α : Type} (s : Finset α) {f : ι → α → ℝ} {g : α → L}
    (h : ∀ i, T.rel (fun t => f t i) (g i)) :
    T.rel (fun t => ∑ i ∈ s, f t i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using T.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact T.add (h i) ih

end Bridge
end QSR.Integration.Transport
