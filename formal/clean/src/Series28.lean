import Bridge28
import Solve28

/-! Transport of vector series. The arclength operator acts on each
coefficient as a function, so no pointwise evaluation of its derivative
at a chosen initial value is used. -/
noncomputable section
namespace QSR.Integration.Transport.Bridge
open QSR.Projection QSR.Projection.Gauged

variable {ι L : Type} [Field L] {T : Bridge ι L}

def VR (T : Bridge ι L) (P : ι → Series (Vec ℝ)) (Q : Unit → Series (Vec L)) : Prop :=
  ∀ n i, T.VecRel (fun s => P s n i) (Q () n i)

private theorem vZero (T : Bridge ι L) : T.VecRel (fun _ => 0) 0 :=
  ⟨T.zero,T.zero,T.zero⟩

private theorem vAdd {p q : ι → Vec ℝ} {x y : Vec L}
    (a : T.VecRel p x) (b : T.VecRel q y) : T.VecRel (fun s => p s + q s) (x+y) :=
  ⟨T.add a.1 b.1,T.add a.2.1 b.2.1,T.add a.2.2 b.2.2⟩

private theorem vSub {p q : ι → Vec ℝ} {x y : Vec L}
    (a : T.VecRel p x) (b : T.VecRel q y) : T.VecRel (fun s => p s - q s) (x-y) :=
  ⟨T.sub a.1 b.1,T.sub a.2.1 b.2.1,T.sub a.2.2 b.2.2⟩

private theorem vScale {p : ι → ℝ} {q : ι → Vec ℝ} {x : L} {y : Vec L}
    (a : T.rel p x) (b : T.VecRel q y) : T.VecRel (fun s => scale (p s) (q s)) (scale x y) :=
  ⟨T.mul a b.1,T.mul a b.2.1,T.mul a b.2.2⟩

private theorem vCross {p q : ι → Vec ℝ} {x y : Vec L}
    (a : T.VecRel p x) (b : T.VecRel q y) : T.VecRel (fun s => cross (p s) (q s)) (cross x y) :=
  ⟨T.sub (T.mul a.2.1 b.2.2) (T.mul a.2.2 b.2.1),
   T.sub (T.mul a.2.2 b.1) (T.mul a.1 b.2.2),
   T.sub (T.mul a.1 b.2.1) (T.mul a.2.1 b.1)⟩

private theorem vDot {p q : ι → Vec ℝ} {x y : Vec L}
    (a : T.VecRel p x) (b : T.VecRel q y) : T.rel (fun s => dot (p s) (q s)) (dot x y) :=
  T.add (T.add (T.mul a.1 b.1) (T.mul a.2.1 b.2.1)) (T.mul a.2.2 b.2.2)

private theorem vSum {α : Type} (s : Finset α) {p : ι → α → Vec ℝ} {q : α → Vec L}
    (a : ∀ i, T.VecRel (fun t => p t i) (q i)) :
    T.VecRel (fun t => ∑ i ∈ s, p t i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using vZero T
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact vAdd (a i) ih

variable {P S : ι → Series (Vec ℝ)} {Q W : Unit → Series (Vec L)}
  {c : Params ℝ ι} {b : Params L Unit}

theorem VR.add (h : T.VR P Q) (g : T.VR S W) :
    T.VR (fun s => P s + S s) (fun s => Q s + W s) :=
  fun n i => vAdd (h n i) (g n i)

theorem VR.restrict (h : T.VR P Q) (d : ℕ) :
    T.VR (fun s => restrict d (P s)) (fun s => restrict d (Q s)) := by
  intro n i
  by_cases a : n < d ∧ i ≤ n
  · simp only [Gauged.restrict,if_pos a]
    exact h n i
  · simp only [Gauged.restrict,if_neg a]
    exact vZero T

theorem VR.dX (h : T.VR P Q) : T.VR (fun s => dX (P s)) (fun s => dX (Q s)) :=
  fun n i => vScale (T.sub (T.add (T.nat n) T.one) (T.nat i)) (h (n+1) i)

theorem VR.dY (h : T.VR P Q) : T.VR (fun s => dY (P s)) (fun s => dY (Q s)) :=
  fun n i => vScale (T.add (T.nat i) T.one) (h (n+1) (i+1))

theorem VR.radial (h : T.VR P Q) : T.VR (fun s => radial (P s)) (fun s => radial (Q s)) :=
  fun n i => vScale (T.nat n) (h n i)

theorem VR.jterm (h : T.VR P Q) (a : T.Data c b) :
    T.VR (fun s => jterm c (P s)) (fun s => jterm b (Q s)) := by
  intro n i
  unfold Gauged.jterm
  apply vSub
  · exact vScale (T.mul a.b (T.add (T.nat i) T.one)) (h n (i+1))
  · by_cases e : i = 0
    · simp only [if_pos e]
      exact vZero T
    · simp only [if_neg e]
      exact vScale (T.mul a.a (T.sub (T.add (T.nat n) T.one) (T.nat i))) (h n (i-1))

theorem VR.arc (h : T.VR P Q) (a : T.Data c b) : T.VR (arc c P) (arc b Q) := by
  intro n i
  by_cases e : n = 0
  · by_cases v : i = 0
    · simp only [Gauged.arc,if_pos e,if_pos v]
      exact ⟨T.one,T.zero,T.zero⟩
    · simp only [Gauged.arc,if_pos e,if_neg v]
      exact vZero T
  · simp only [Gauged.arc,if_neg e]
    obtain ⟨x,y,z⟩ := h n i
    exact ⟨T.sub (a.D (g:=fun s => (Q s n i).1) x) (T.mul a.k y),
      T.sub (T.add (a.D (g:=fun s => (Q s n i).2.1) y) (T.mul a.k x)) (T.mul a.τ z),
      T.add (a.D (g:=fun s => (Q s n i).2.2) z) (T.mul a.τ y)⟩

theorem VR.cross (h : T.VR P Q) (g : T.VR S W) :
    T.VR (fun s => conv cross (P s) (S s)) (fun s => conv cross (Q s) (W s)) := by
  intro n i
  unfold conv
  apply vSum
  intro k
  apply vSum
  intro j
  exact vCross (h k j) (g (n-k) (i-j))

theorem VR.dot (h : T.VR P Q) (g : T.VR S W) (n i : ℕ) :
    T.rel (fun s => conv dot (P s) (S s) n i) (conv dot (Q ()) (W ()) n i) := by
  unfold conv
  apply T.sum
  intro k
  apply T.sum
  intro j
  exact vDot (h k j) (g (n-k) (i-j))

theorem VR.scale (h : T.VR P Q) {x : Series ℝ} {y : Series L}
    (a : ∀ n i, T.rel (fun _ => x n i) (y n i)) :
    T.VR (fun s => conv scale x (P s)) (fun s => conv scale y (Q s)) := by
  intro n i
  unfold conv
  apply vSum
  intro k
  apply vSum
  intro j
  exact vScale (a k j) (h (n-k) (i-j))

theorem pos_rel (a : T.Data c b)
    {p : Position ℝ ι 2} {q : Position L Unit 2}
    {r : Position ℝ ι 3} {w : Position L Unit 3}
    (p2 : T.PosRel p q) (p3 : T.PosRel r w) : T.VR (pos c p r) (pos b q w) := by
  intro n i
  match n with
  | 0 => exact vZero T
  | 1 =>
    match i with
    | 0 => exact ⟨T.zero,T.div T.one a.k a.hk,T.mul a.k a.S⟩
    | 1 => exact ⟨T.zero,T.zero,a.k⟩
    | _+2 => exact vZero T
  | 2 => exact posVec_rel p2 i
  | 3 => exact posVec_rel p3 i
  | _+4 => exact vZero T

end QSR.Integration.Transport.Bridge
