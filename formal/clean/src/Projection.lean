import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Homogeneous projections in the Frenet chart

The coefficient indexed by i in a form of degree d multiplies X^(d-i) Y^i.
The coefficients are functions on an entire axis parameter set. Thus uniqueness
at one step can be used inside the next step even when derivatives occur.
Lower-degree contributions to the four residuals can be arbitrary functions
of the previously determined positions. No residual of the recursive candidate
is assumed to be zero.

This file starts at the coefficient formulas. It does not derive the chart
or the four tensor identities for the actual field.
-/
noncomputable section
namespace QSR.Projection

variable {K ι : Type*} [Field K] {d : ℕ}

abbrev Form (K ι : Type*) (n : ℕ) := Fin (n+1) → ι → K

/-- Split the binormal component into the pure X power h and its Y tail v.
The tangent and normal components are t,u. -/
structure Position (K ι : Type*) (d : ℕ) where
  t : Form K ι d
  u : Form K ι d
  h : ι → K
  v : Fin d → ι → K

/-- Parameters in the degree-d terms. The first transverse coefficients
of B (in tangent, normal, binormal order) are left completely free.
D acts on coefficient functions and need not be a derivation here. -/
structure Frame (K ι : Type*) where
  k : ι → K
  S : ι → K
  τ : ι → K
  a : K
  b : K
  D : (ι → K) → ι → K
  BX : ι → K × K × K
  BY : ι → K × K × K

structure Lower (K ι : Type*) (d : ℕ) where
  rad : Form K ι d
  lng : Form K ι d
  vol : Fin d → ι → K
  rot : Fin d → ι → K

def atY {n : ℕ} (p : Fin n → ι → K) (i : ℕ) : ι → K :=
  if h : i < n then p ⟨i,h⟩ else 0

def vCoeff (p : Position K ι d) : ℕ → ι → K
  | 0 => p.h
  | i+1 => atY p.v i

/-- Coefficient i of (-aY ∂X + bX ∂Y) applied to a degree d polynomial. -/
def spin (f : Frame K ι) (d : ℕ) (p : ℕ → ι → K) (i : ℕ) (s : ι) : K :=
  f.b * ((i:K)+1) * p (i+1) s -
    if i = 0 then 0 else f.a * ((d:K)+1-i) * p (i-1) s

def tangential (f : Frame K ι) (t : Form K ι d) (i : Fin (d+1)) (s : ι) : K :=
  2 * f.D (t i) s + spin f d (atY t) i.val s

def area (f : Frame K ι) (u : Form K ι d) (i : Fin d) (s : ι) : K :=
  f.k s * (((d:K)-i.val) * u i.castSucc s - f.S s * ((i.val:K)+1) * u i.succ s)

/-- The normal and binormal components of D P + Ω P + j(P)
at the current degree. -/
def normal (f : Frame K ι) (p : Position K ι d) (i : ℕ) (s : ι) : K :=
  f.D (atY p.u i) s + f.k s * atY p.t i s - f.τ s * vCoeff p i s +
    spin f d (atY p.u) i s

def binormal (f : Frame K ι) (p : Position K ι d) (i : ℕ) (s : ι) : K :=
  f.D (vCoeff p i) s + f.τ s * atY p.u i s + spin f d (vCoeff p) i s

def pairing (p : Position K ι d) (i : ℕ) (s : ι) (c : K × K × K) : K :=
  c.1 * atY p.t i s + c.2.1 * atY p.u i s + c.2.2 * vCoeff p i s

/-- Degree d-1 of B_X·P_Y − B_Y·P_X minus prescribed curl.
The two endpoint pairs in the convolution are (d,1) and (1,d). -/
def curlRow (f : Frame K ι) (g : Lower K ι d) (p : Position K ι d)
    (i : ℕ) (s : ι) : K :=
  atY g.rot i s +
    ((d:K)-i) * (f.k s * binormal f p i s - pairing p i s (f.BY s)) +
    ((i:K)+1) * (pairing p (i+1) s (f.BX s) -
      normal f p (i+1) s / f.k s - f.k s * f.S s * binormal f p (i+1) s)

/-- All radial, longitudinal and volume coefficients plus only the
Y-linear coefficient of curl. -/
def Projected (f : Frame K ι) (g : Lower K ι d) (p : Position K ι d) : Prop :=
  (∀ i s, g.rad i s + (d:K)*p.t i s = 0) ∧
  (∀ i s, g.lng i s + tangential f p.t i s - 2*f.k s*p.u i s = 0) ∧
  (∀ i s, g.vol i s + area f p.u i s + ((i.val:K)+1)*p.v i s / f.k s = 0) ∧
  ∀ s, curlRow f g p 1 s = 0

/-- These are the four full homogeneous equations on a proposed position. -/
def Compatible (f : Frame K ι) (g : Lower K ι d) (p : Position K ι d) : Prop :=
  (∀ i s, g.rad i s + (d:K)*p.t i s = 0) ∧
  (∀ i s, g.lng i s + tangential f p.t i s - 2*f.k s*p.u i s = 0) ∧
  (∀ i s, g.vol i s + area f p.u i s + ((i.val:K)+1)*p.v i s / f.k s = 0) ∧
  ∀ i, i < d → ∀ s, curlRow f g p i s = 0

/-- The mixed curl pivot is a consequence of the two endpoint pairs.
In particular no derivative of the free pure X coefficient is left. -/
theorem curl_pivot (f : Frame K ι) (g : Lower K ι d) (p : Position K ι d)
    (r : ι → K) (s : ι) :
    curlRow f g {p with h := r} 1 s =
      curlRow f g p 1 s - f.a * f.k s * d * ((d:K)-1) * (r s - p.h s) := by
  simp [curlRow, binormal, normal, vCoeff, spin, pairing]
  ring

def partialSolve (f : Frame K ι) (g : Lower K ι d) : Position K ι d :=
  let t : Form K ι d := fun i s => - g.rad i s / (d:K)
  let u : Form K ι d := fun i s => (g.lng i s + tangential f t i s) / (2*f.k s)
  let v : Fin d → ι → K := fun i s =>
    -(g.vol i s + area f u i s) * f.k s / ((i.val:K)+1)
  ⟨t,u,0,v⟩

def solve (f : Frame K ι) (g : Lower K ι d) : Position K ι d :=
  let p := partialSolve f g
  {p with h := fun s => curlRow f g p 1 s / (f.a * f.k s * d * ((d:K)-1))}

variable [CharZero K]

private theorem cast_pivots (hd : 2 ≤ d) :
    (d:K) ≠ 0 ∧ (d:K)-1 ≠ 0 := by
  constructor
  · exact_mod_cast (show d ≠ 0 by omega)
  · apply sub_ne_zero.mpr
    exact_mod_cast (show d ≠ 1 by omega)

private theorem step_ne (i : ℕ) : (i:K)+1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero i

theorem solve_projected (f : Frame K ι) (g : Lower K ι d) (hd : 2 ≤ d)
    (ha : f.a ≠ 0) (hk : ∀ s, f.k s ≠ 0) : Projected f g (solve f g) := by
  obtain ⟨hd₀,hd₁⟩ := cast_pivots (K := K) hd
  refine ⟨?_,?_,?_,?_⟩
  · intro i s
    change g.rad i s + d * (- g.rad i s / (d:K)) = 0
    field_simp
    ring
  · intro i s
    change _ - 2*f.k s*((g.lng i s + tangential f (solve f g).t i s)/(2*f.k s)) = 0
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ (mul_ne_zero (show (2:K) ≠ 0 by norm_num) (hk s))).symm
  · intro i s
    have hi := step_ne (K := K) i.val
    have hs := hk s
    change _ + ((i.val:K)+1) * (-(g.vol i s + area f (solve f g).u i s) * f.k s /
      ((i.val:K)+1)) / f.k s = 0
    field_simp
    ring
  · intro s
    have hne := mul_ne_zero (mul_ne_zero (mul_ne_zero ha (hk s)) hd₀) hd₁
    unfold solve
    simp only [curl_pivot, show (partialSolve f g).h s = 0 by rfl, sub_zero,
      mul_div_cancel₀ _ hne, sub_self]

theorem projected_unique (f : Frame K ι) (g : Lower K ι d) (hd : 2 ≤ d)
    (ha : f.a ≠ 0) (hk : ∀ s, f.k s ≠ 0)
    {p q : Position K ι d} (hp : Projected f g p) (hq : Projected f g q) :
    p = q := by
  obtain ⟨hd₀,hd₁⟩ := cast_pivots (K := K) hd
  have ht : p.t = q.t := by
    funext i s
    exact mul_left_cancel₀ hd₀ (add_left_cancel ((hp.1 i s).trans (hq.1 i s).symm))
  have hu : p.u = q.u := by
    funext i s
    have eq := (sub_eq_zero.mp (hp.2.1 i s)).symm
    rw [ht, sub_eq_zero.mp (hq.2.1 i s)] at eq
    exact mul_left_cancel₀ (mul_ne_zero (show (2:K) ≠ 0 by norm_num) (hk s)) eq
  have hv : p.v = q.v := by
    funext i s
    have eq := hp.2.2.1 i s
    rw [hu] at eq
    have divEq := add_left_cancel (eq.trans (hq.2.2.1 i s).symm)
    exact mul_left_cancel₀ (step_ne (K := K) i.val)
      ((div_left_inj' (hk s)).mp divEq)
  have same : q = {p with h := q.h} := by
    rw [ht, hu, hv]
  have hh : q.h = p.h := by
    funext s
    have heq : curlRow f g {p with h := q.h} 1 s = 0 := by
      rw [← same, hq.2.2.2]
    rw [curl_pivot, hp.2.2.2, zero_sub, neg_eq_zero] at heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ha (hk s)) hd₀) hd₁))
  rw [hh] at same
  exact same.symm

theorem solve_unique (f : Frame K ι) (g : Lower K ι d) (hd : 2 ≤ d)
    (ha : f.a ≠ 0) (hk : ∀ s, f.k s ≠ 0)
    {p : Position K ι d} : Projected f g p ↔ p = solve f g := by
  have h := solve_projected f g hd ha hk
  exact ⟨fun hp => projected_unique f g hd ha hk hp h, fun eq => eq.symm ▸ h⟩

theorem compatible_iff (f : Frame K ι) (g : Lower K ι d) (hd : 2 ≤ d)
    (ha : f.a ≠ 0) (hk : ∀ s, f.k s ≠ 0)
    (p : Position K ι d) :
    Compatible f g p ↔ p = solve f g ∧
      (∀ i, i < d → i ≠ 1 → ∀ s, curlRow f g (solve f g) i s = 0) := by
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    have h := (solve_unique f g hd ha hk).mp
      (show Projected f g p from ⟨h₁,h₂,h₃,h₄ 1 (by omega)⟩)
    exact ⟨h,fun i hi _ => h ▸ h₄ i hi⟩
  · rintro ⟨rfl',h⟩
    subst p
    obtain ⟨h₁,h₂,h₃,h₄⟩ := solve_projected f g hd ha hk
    refine ⟨h₁,h₂,h₃, fun i hi => ?_⟩
    by_cases he : i = 1
    · subst i
      exact h₄
    · exact h i hi he

/-- Lower-degree tensor convolutions at each degree may depend on all
previous position coefficients and their derivatives. -/
structure Layers (K ι : Type*) where
  two : Lower K ι 2
  three : Position K ι 2 → Lower K ι 3
  four : Position K ι 2 → Position K ι 3 → Lower K ι 4

def jet2 (f : Frame K ι) (g : Layers K ι) := solve f g.two
def jet3 (f : Frame K ι) (g : Layers K ι) := solve f (g.three (jet2 f g))
def jet4 (f : Frame K ι) (g : Layers K ι) := solve f (g.four (jet2 f g) (jet3 f g))

def full (f : Frame K ι) (g : Layers K ι)
    (p : Position K ι 2) (q : Position K ι 3) (r : Position K ι 4) : Prop :=
  Compatible f g.two p ∧ Compatible f (g.three p) q ∧ Compatible f (g.four p q) r

/-- The fixed monomial list R, Y3, X3, F1, F2, F3.
Indices 2 and 3 at the last degree mean XY² and Y³ respectively. -/
def six (f : Frame K ι) (g : Layers K ι) : Prop :=
  (∀ s, curlRow f g.two (jet2 f g) 0 s = 0) ∧
  (∀ s, curlRow f (g.three (jet2 f g)) (jet3 f g) 2 s = 0) ∧
  (∀ s, curlRow f (g.three (jet2 f g)) (jet3 f g) 0 s = 0) ∧
  (∀ s, curlRow f (g.four (jet2 f g) (jet3 f g)) (jet4 f g) 2 s = 0) ∧
  (∀ s, curlRow f (g.four (jet2 f g) (jet3 f g)) (jet4 f g) 3 s = 0) ∧
   ∀ s, curlRow f (g.four (jet2 f g) (jet3 f g)) (jet4 f g) 0 s = 0

/-- Recursion is forced on the given position. Conversely no additional
conditions are needed to solve all four projections at these three degrees. -/
theorem jet_recovery (f : Frame K ι) (g : Layers K ι) (ha : f.a ≠ 0)
    (hk : ∀ s, f.k s ≠ 0)
    (p : Position K ι 2) (q : Position K ι 3) (r : Position K ι 4) :
    full f g p q r ↔
      p = jet2 f g ∧ q = jet3 f g ∧ r = jet4 f g ∧ six f g := by
  rw [full, compatible_iff _ _ (by decide) ha hk p, compatible_iff _ _ (by decide) ha hk q,
    compatible_iff _ _ (by decide) ha hk r]
  constructor
  · rintro ⟨⟨hp,e2⟩,⟨hq,e3⟩,hr,e4⟩
    subst p q r
    exact ⟨rfl,rfl,rfl, e2 0 (by decide) (by decide),
      e3 2 (by decide) (by decide),e3 0 (by decide) (by decide),
      e4 2 (by decide) (by decide),e4 3 (by decide) (by decide),
      e4 0 (by decide) (by decide)⟩
  · rintro ⟨rfl,rfl,rfl,hR,hY,hX,h₁,h₂,h₃⟩
    refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩,rfl,?_⟩
    · intro i hi h
      obtain rfl : i = 0 := by omega
      exact hR
    · intro i hi h
      rcases (show i = 0 ∨ i = 2 by omega) with rfl | rfl
      · exact hX
      · exact hY
    · intro i hi h
      rcases (show i = 0 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl
      · exact h₃
      · exact h₁
      · exact h₂

theorem six_iff (f : Frame K ι) (g : Layers K ι) (ha : f.a ≠ 0)
    (hk : ∀ s, f.k s ≠ 0) :
    six f g ↔ ∃ p q r, full f g p q r := by
  constructor
  · intro h
    exact ⟨_,_,_,(jet_recovery f g ha hk _ _ _).mpr ⟨rfl,rfl,rfl,h⟩⟩
  · rintro ⟨p,q,r,h⟩
    exact ((jet_recovery f g ha hk p q r).mp h).2.2.2

end QSR.Projection

/-! ## The lower tensors from the fixed twenty-five parameters

A bivariate series is indexed by total degree and Y exponent.
Every convolution is a finite sum, even for the arclength-dependent inputs.
The convention on degree-four common density is M₄ = 0. -/
namespace QSR.Projection.Gauged

variable {K ι : Type*} [Field K] {d : ℕ}

abbrev Vec (K : Type*) := K × K × K
abbrev Series (A : Type*) := ℕ → ℕ → A

structure Params (K ι : Type*) where
  k : ι → K
  S : ι → K
  τ : ι → K
  D : (ι → K) → ι → K
  a : K
  b : K
  lam : K
  K₀ : K
  C₂ : K
  n₂ : K
  p₂ : Fin 3 → K
  m₂ : Fin 3 → K
  f₃ : Fin 4 → K
  m₃ : Fin 4 → K
  f₄ : Fin 5 → K

def vec (t u v : K) : Vec K := (t,u,v)
def scale (a : K) (z : Vec K) : Vec K := (a*z.1,a*z.2.1,a*z.2.2)
def dot (x y : Vec K) : K := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2
def cross (x y : Vec K) : Vec K :=
  (x.2.1*y.2.2-x.2.2*y.2.1, x.2.2*y.1-x.1*y.2.2, x.1*y.2.1-x.2.1*y.1)

def conv {A B C : Type*} [AddCommMonoid C] (pair : A → B → C)
    (u : Series A) (v : Series B) : Series C := fun n i =>
  ∑ h ∈ Finset.range (n+1), ∑ j ∈ Finset.range (i+1), pair (u h j) (v (n-h) (i-j))

def term (n i : ℕ) (c : K) : Series K := fun m j =>
  if m = n ∧ j = i then c else 0

def form (n : ℕ) (c : Fin (n+1) → K) : Series K := fun m j =>
  if m = n then (if h : j ≤ n then c ⟨j,Nat.lt_succ_of_le h⟩ else 0) else 0

def ψ (c : Params K ι) := term 2 0 (c.b/2) + term 2 2 (c.a/2)
def c₁ (c : Params K ι) := -(c.lam+c.K₀)/2
def density (c : Params K ι) : Series K :=
  term 0 0 1 - term 1 0 1 + form 2 c.m₂ + form 3 c.m₃
def current (c : Params K ι) : Series K :=
  density c + term 1 0 2 + form 2 c.p₂ + (fun n i => c₁ c * ψ c n i) +
    form 3 c.f₃ + form 4 c.f₄
def strengthPair (c : Params K ι) : Series K :=
  term 0 0 1 + (fun n i => c₁ c * ψ c n i) +
    (fun n i => c.C₂ * conv (· * ·) (ψ c) (ψ c) n i)
def curlTarget (c : Params K ι) : Series K :=
  let Pa := term 0 0 (-c.lam-c₁ c) +
    (fun n i => (c.n₂ - (c₁ c)^2 - 2*c.C₂) * ψ c n i)
  let Ca := term 0 0 (c₁ c) + (fun n i => 2*c.C₂ * ψ c n i)
  (-(conv (· * ·) (density c) Pa + conv (· * ·) (current c) Ca))

def radialTarget (c : Params K ι) : Series K := fun n i =>
  if n = 3 ∧ i = 1 then c.K₀ / 2
  else if n = 4 ∧ 1 ≤ i ∧ i ≤ 3 then curlTarget c 2 (i-1) / (4-(i:K))
  else 0

def dX (P : Series (Vec K)) : Series (Vec K) := fun n i =>
  scale ((n:K)+1-i) (P (n+1) i)
def dY (P : Series (Vec K)) : Series (Vec K) := fun n i =>
  scale ((i:K)+1) (P (n+1) (i+1))
def radial (P : Series (Vec K)) : Series (Vec K) := fun n i => scale n (P n i)
def jterm (c : Params K ι) (P : Series (Vec K)) : Series (Vec K) := fun n i =>
  scale (c.b*((i:K)+1)) (P n (i+1)) -
    if i = 0 then 0 else scale (c.a*((n:K)+1-i)) (P n (i-1))

def posVec (p : Position K ι d) (s : ι) (i : ℕ) : Vec K :=
  (atY p.t i s,atY p.u i s,vCoeff p i s)

/-- Position displacement up to degree three, before restriction to the lower terms. -/
def pos (c : Params K ι) (p : Position K ι 2) (q : Position K ι 3)
    (s : ι) : Series (Vec K)
  | 1, 0 => (0,1/c.k s,c.k s * c.S s)
  | 1, 1 => (0,0,c.k s)
  | 2, i => posVec p s i
  | 3, i => posVec q s i
  | _, _ => 0

def restrict {A : Type*} [Zero A] (d : ℕ) (P : Series A) : Series A :=
  fun n i => if n < d ∧ i ≤ n then P n i else 0

def arc (c : Params K ι) (P : ι → Series (Vec K)) (s : ι) : Series (Vec K) :=
  fun n i =>
    if n = 0 then (if i = 0 then (1,0,0) else 0) else
      let t := fun y => (P y n i).1
      let u := fun y => (P y n i).2.1
      let v := fun y => (P y n i).2.2
      (c.D t s-c.k s*u s,c.D u s+c.k s*t s-c.τ s*v s,c.D v s+c.τ s*u s)

def invM (c : Params K ι) : Series K :=
  let h := term 0 0 1 - density c
  let sq := conv (· * ·) h h
  term 0 0 1 + h + sq + conv (· * ·) sq h

def numerator (c : Params K ι) (d : ℕ) (P : ι → Series (Vec K)) (s : ι) :
    Series (Vec K) :=
  conv scale (current c) (restrict d (arc c P s)) + jterm c (restrict d (P s))

def magnetic (c : Params K ι) (d : ℕ) (P : ι → Series (Vec K)) (s : ι) :=
  restrict d (conv scale (invM c) (numerator c d P s))

def emptyPos (d : ℕ) : Position K ι d := ⟨0,0,0,0⟩

def frame (c : Params K ι) : Frame K ι :=
  let first := magnetic c 2 (pos c (emptyPos 2) (emptyPos 3))
  ⟨c.k,c.S,c.τ,c.a,c.b,c.D,fun s => first s 1 0,fun s => first s 1 1⟩

/-- Constant terms of the four residuals as polynomials in the unknown
position of degree d. Clearing the density in the first two residuals
is legitimate when the equations at smaller degrees hold. -/
def lower (c : Params K ι) (d : ℕ) (P : ι → Series (Vec K)) : Lower K ι d :=
  let F := fun s => restrict d (P s)
  let V := fun s => restrict d (arc c P s)
  let N := numerator c d P
  let B := magnetic c d P
  ⟨fun i s => conv dot (N s) (radial (F s)) d i.val -
      conv (· * ·) (density c) (radialTarget c) d i.val,
   fun i s => conv dot (N s) (V s) d i.val -
      conv (· * ·) (density c) (strengthPair c) d i.val,
   fun i s => conv dot (V s) (conv cross (dX (F s)) (dY (F s))) (d-1) i.val -
      density c (d-1) i.val,
   fun i s => conv dot (dX (B s)) (dY (F s)) (d-1) i.val -
      conv dot (dY (B s)) (dX (F s)) (d-1) i.val - curlTarget c (d-1) i.val⟩

def layers (c : Params K ι) : Layers K ι :=
  ⟨lower c 2 (pos c (emptyPos 2) (emptyPos 3)),
   fun p => lower c 3 (pos c p (emptyPos 3)),
   fun p q => lower c 4 (pos c p q)⟩

/-! ## Endpoint pairings for a homogeneous correction

Here deltaV and deltaB are the top coefficients of the Frenet derivative
and of the physical magnetic field when a position layer is inserted.
Inserting them into the four geometric tensors gives the triangular
scalar expressions used above. -/

def eT : Vec K := (1,0,0)
def eX (f : Frame K ι) (s : ι) : Vec K := (0,1 / f.k s, f.k s * f.S s)
def eY (f : Frame K ι) (s : ι) : Vec K := (0,0,f.k s)

def deltaV (f : Frame K ι) (p : Position K ι d) (i : ℕ) (s : ι) : Vec K :=
  (f.D (atY p.t i) s - f.k s * atY p.u i s,
   f.D (atY p.u i) s + f.k s * atY p.t i s - f.τ s * vCoeff p i s,
   f.D (vCoeff p i) s + f.τ s * atY p.u i s)

def deltaB (f : Frame K ι) (p : Position K ι d) (i : ℕ) (s : ι) : Vec K :=
  deltaV f p i s +
    (spin f d (atY p.t) i s,spin f d (atY p.u) i s,spin f d (vCoeff p) i s)

def radEnd (p : Position K ι d) (i : Fin (d+1)) (s : ι) : K :=
  dot eT (scale d (posVec p s i.val))

def lngEnd (f : Frame K ι) (p : Position K ι d) (i : Fin (d+1)) (s : ι) : K :=
  dot eT (deltaV f p i.val s) + dot (deltaB f p i.val s) eT

def volEnd (f : Frame K ι) (p : Position K ι d) (i : Fin d) (s : ι) : K :=
  dot eT (cross (scale ((d:K)-i.val) (posVec p s i.val)) (eY f s)) +
  dot eT (cross (eX f s) (scale ((i.val:K)+1) (posVec p s (i.val+1))))

def rotEnd (f : Frame K ι) (p : Position K ι d) (i : ℕ) (s : ι) : K :=
  dot (scale ((d:K)-i) (deltaB f p i s)) (eY f s) +
    dot (f.BX s) (scale ((i:K)+1) (posVec p s (i+1))) -
    dot (scale ((i:K)+1) (deltaB f p (i+1) s)) (eX f s) -
    dot (f.BY s) (scale ((d:K)-i) (posVec p s i))

theorem radial_change (p : Position K ι d) (i : Fin (d+1)) (s : ι) :
    radEnd p i s = (d:K) * p.t i s := by
  simp [radEnd, dot, eT, scale, posVec, atY, i.isLt]

theorem longitudinal_change (f : Frame K ι) (p : Position K ι d)
    (i : Fin (d+1)) (s : ι) :
    lngEnd f p i s = tangential f p.t i s - 2 * f.k s * p.u i s := by
  simp [lngEnd, dot, eT, deltaB, deltaV, tangential, atY, i.isLt]
  ring

theorem volume_change (f : Frame K ι) (p : Position K ι d) (i : Fin d) (s : ι) :
    volEnd f p i s = area f p.u i s + ((i.val:K)+1)*p.v i s / f.k s := by
  simp [volEnd, dot, cross, scale, eT, eX, eY, posVec, area, vCoeff, atY,
    i.isLt, Nat.lt_succ_of_lt i.isLt, Nat.succ_lt_succ i.isLt, Fin.succ,
    Fin.castSucc, Fin.castAdd, Fin.castLE, div_eq_mul_inv]
  ring

theorem curl_change (f : Frame K ι) (g : Lower K ι d) (p : Position K ι d)
    (i : ℕ) (s : ι) :
    atY g.rot i s + rotEnd f p i s = curlRow f g p i s := by
  simp [rotEnd, dot, scale, eX, eY, posVec, deltaB, deltaV, curlRow,
    binormal, normal, pairing, div_eq_mul_inv]
  ring

/-- Four tensor equations on one unconstrained position layer. -/
def Endpoint (f : Frame K ι) (g : Lower K ι d) (p : Position K ι d) : Prop :=
  (∀ i s, g.rad i s + radEnd p i s = 0) ∧
  (∀ i s, g.lng i s + lngEnd f p i s = 0) ∧
  (∀ i s, g.vol i s + volEnd f p i s = 0) ∧
  ∀ i, i < d → ∀ s, atY g.rot i s + rotEnd f p i s = 0

theorem endpoint_iff (f : Frame K ι) (g : Lower K ι d) (p : Position K ι d) :
    Endpoint f g p ↔ Compatible f g p := by
  simp only [Endpoint, Compatible, radial_change, longitudinal_change,
    volume_change, curl_change, add_sub_assoc, add_assoc]

def FourTensors (c : Params K ι)
    (p : Position K ι 2) (q : Position K ι 3) (r : Position K ι 4) : Prop :=
  Endpoint (frame c) (layers c).two p ∧ Endpoint (frame c) ((layers c).three p) q ∧
  Endpoint (frame c) ((layers c).four p q) r

variable [CharZero K]

theorem tensor_jet_recovery (c : Params K ι) (ha : c.a ≠ 0)
    (hk : ∀ s, c.k s ≠ 0)
    (p : Position K ι 2) (q : Position K ι 3) (r : Position K ι 4) :
    FourTensors c p q r ↔
      p = jet2 (frame c) (layers c) ∧ q = jet3 (frame c) (layers c) ∧
      r = jet4 (frame c) (layers c) ∧ six (frame c) (layers c) := by
  simp only [FourTensors, endpoint_iff]
  exact jet_recovery (frame c) (layers c) ha hk p q r

theorem six_tensor_iff (c : Params K ι) (ha : c.a ≠ 0) (hk : ∀ s, c.k s ≠ 0) :
    six (frame c) (layers c) ↔ ∃ p q r, FourTensors c p q r := by
  simp only [FourTensors, endpoint_iff]
  exact six_iff (frame c) (layers c) ha hk

end QSR.Projection.Gauged

namespace QSR.Projection.Gauged
variable {K ι : Type*} [Field K]

section
variable {A B C : Type*} [AddCommMonoid C] (z : A → B → C)
  (u : Series A) (v : Series B)

private theorem conv00 : conv z u v 0 0 = z (u 0 0) (v 0 0) := by
  simp [conv]
private theorem conv01 : conv z u v 0 1 = z (u 0 0) (v 0 1) + z (u 0 1) (v 0 0) := by
  simp [conv, Finset.sum_range_succ]
private theorem conv10 : conv z u v 1 0 = z (u 0 0) (v 1 0) + z (u 1 0) (v 0 0) := by
  simp [conv, Finset.sum_range_succ]
private theorem conv11 : conv z u v 1 1 =
    z (u 0 0) (v 1 1) + z (u 0 1) (v 1 0) +
      (z (u 1 0) (v 0 1) + z (u 1 1) (v 0 0)) := by
  simp [conv, Finset.sum_range_succ]
end

/-- The two first magnetic columns, read directly from the truncated series. -/
theorem magnetic_columns (c : Params K ι) (s : ι) (hk : c.k s ≠ 0)
    (hzero : c.D 0 s = 0) :
    (frame c).BX s =
      (1, c.D (fun y => 1 / c.k y) s - c.τ s * (c.k s * c.S s),
        c.D (fun y => c.k y * c.S y) s + c.τ s / c.k s + c.b * c.k s) ∧
    (frame c).BY s =
      (0, - c.τ s * c.k s - c.a / c.k s, c.D c.k s - c.a * (c.k s * c.S s)) := by
  have hz : c.D (fun _ => 0) s = 0 := hzero
  simp [frame, magnetic, invM, numerator, conv00, conv01, conv10, conv11,
    restrict, current, density, term, form, ψ, jterm, arc, pos, scale, hzero, hz, hk]
  ring_nf
  trivial

def axialCurl (f : Frame K ι) (s : ι) : K :=
  dot (f.BX s) (eY f s) - dot (f.BY s) (eX f s)

theorem axialCurl_formula (c : Params K ι) (s : ι) (hk : c.k s ≠ 0)
    (hzero : c.D 0 s = 0)
    (prod : c.D (fun y => c.k y * c.S y) s = c.D c.k s * c.S s + c.k s * c.D c.S s) :
    axialCurl (frame c) s =
      2*c.τ s + c.a/(c.k s)^2 + (c.k s)^2*(c.b+c.a*(c.S s)^2+c.D c.S s) := by
  obtain ⟨hx,hy⟩ := magnetic_columns c s hk hzero
  unfold axialCurl
  rw [hx,hy,prod]
  simp only [dot, eX, eY, show (frame c).k = c.k by rfl,
    show (frame c).S = c.S by rfl]
  field_simp
  ring
end QSR.Projection.Gauged
