import Bridge28

/-! Transfer the mixed curl and the triangular solve coefficient by coefficient.
The field on the right has a one-point parameter space. All nonzero tests
are made on the physical coefficient functions on the left. -/
noncomputable section
namespace QSR.Integration.Transport.Bridge
open QSR.Projection QSR.Projection.Gauged

variable {ι L : Type} [Field L] {T : Bridge ι L} {d : ℕ}
    {f : Frame ℝ ι} {q : Frame L Unit}
    {g : Lower ℝ ι d} {p : Lower L Unit d}
    {x : Position ℝ ι d} {y : Position L Unit d}

theorem empty_rel (T : Bridge ι L) (d : ℕ) : T.PosRel (emptyPos d) (emptyPos d) :=
  ⟨fun _ => T.zero,fun _ => T.zero,T.zero,fun _ => T.zero⟩

private theorem slot {n : ℕ} {u : Fin n → ι → ℝ} {v : Fin n → Unit → L}
    (a : ∀ i, T.rel (u i) (v i ())) (i : ℕ) : T.rel (atY u i) (atY v i ()) := by
  unfold atY
  split
  · exact a _
  · exact T.zero

private theorem tailSlot (c : T.PosRel x y) (i : ℕ) :
    T.rel (vCoeff x i) (vCoeff y i ()) := by
  cases i with
  | zero => exact c.h
  | succ i => exact slot c.v i

theorem posVec_rel (c : T.PosRel x y) (i : ℕ) :
    T.VecRel (fun s => posVec x s i) (posVec y () i) :=
  ⟨slot c.t i,slot c.u i,tailSlot c i⟩

private theorem swing (a : T.FrameRel f q)
    {v : ℕ → ι → ℝ} {w : ℕ → Unit → L} (h : ∀ i, T.rel (v i) (w i ())) (d i : ℕ) :
    T.rel (spin f d v i) (spin q d w i ()) := by
  have top := T.mul (T.mul a.b (T.add (T.nat i) T.one)) (h (i+1))
  change T.rel (fun s => spin f d v i s) (spin q d w i ())
  by_cases hi : i = 0
  · simp only [spin,if_pos hi]
    exact T.sub top T.zero
  · simp only [spin,if_neg hi]
    exact T.sub top (T.mul (T.mul a.a (T.sub (T.add (T.nat d) T.one) (T.nat i))) (h (i-1)))

private theorem along (a : T.FrameRel f q) {v : Form ℝ ι d} {w : Form L Unit d}
    (h : ∀ i, T.rel (v i) (w i ())) (i : Fin (d+1)) :
    T.rel (tangential f v i) (tangential q w i ()) :=
  T.add (T.mul T.two (a.D (g:=w i) (h i))) (swing a (slot h) d i.val)

private theorem areaCoeff (a : T.FrameRel f q) {v : Form ℝ ι d} {w : Form L Unit d}
    (h : ∀ i, T.rel (v i) (w i ())) (i : Fin d) : T.rel (area f v i) (area q w i ()) :=
  T.mul a.k (T.sub (T.mul (T.sub (T.nat d) (T.nat i.val)) (h i.castSucc))
    (T.mul (T.mul a.S (T.add (T.nat i.val) T.one)) (h i.succ)))

private theorem normalCoeff (a : T.FrameRel f q) (c : T.PosRel x y) (i : ℕ) :
    T.rel (normal f x i) (normal q y i ()) :=
  T.add (T.sub (T.add (a.D (g:=atY y.u i) (slot c.u i)) (T.mul a.k (slot c.t i)))
    (T.mul a.τ (tailSlot c i))) (swing a (slot c.u) d i)

private theorem binormalCoeff (a : T.FrameRel f q) (c : T.PosRel x y) (i : ℕ) :
    T.rel (binormal f x i) (binormal q y i ()) :=
  T.add (T.add (a.D (g:=vCoeff y i) (tailSlot c i)) (T.mul a.τ (slot c.u i)))
    (swing a (tailSlot c) d i)

private theorem pairCoeff (c : T.PosRel x y) (i : ℕ) {v : ι → Vec ℝ} {w : Vec L}
    (h : T.VecRel v w) : T.rel (fun s => pairing x i s (v s)) (pairing y i () w) :=
  T.add (T.add (T.mul h.1 (slot c.t i)) (T.mul h.2.1 (slot c.u i)))
    (T.mul h.2.2 (tailSlot c i))

theorem curl_rel (a : T.FrameRel f q) (b : T.LowRel g p) (c : T.PosRel x y) (i : ℕ) :
    T.rel (curlRow f g x i) (curlRow q p y i ()) :=
  T.add (T.add (slot b.rot i) (T.mul (T.sub (T.nat d) (T.nat i))
    (T.sub (T.mul a.k (binormalCoeff a c i)) (pairCoeff c i a.BY))))
    (T.mul (T.add (T.nat i) T.one)
      (T.sub (T.sub (pairCoeff c (i+1) a.BX) (T.div (normalCoeff a c (i+1)) a.k a.hk))
        (T.mul (T.mul a.k a.S) (binormalCoeff a c (i+1)))))

private theorem partial_rel (a : T.FrameRel f q) (b : T.LowRel g p) (hd : 2 ≤ d) :
    T.PosRel (partialSolve f g) (partialSolve q p) := by
  have d0 : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have ht (i : Fin (d+1)) :
      T.rel ((partialSolve f g).t i) ((partialSolve q p).t i ()) :=
    T.div (T.neg (b.rad i)) (T.nat d) (fun _ => d0)
  have hu (i : Fin (d+1)) :
      T.rel ((partialSolve f g).u i) ((partialSolve q p).u i ()) :=
    T.div (T.add (b.lng i) (along a ht i)) (T.mul T.two a.k)
      (fun s => mul_ne_zero (by norm_num) (a.hk s))
  refine ⟨ht,hu,T.zero,fun i => ?_⟩
  exact T.div (T.mul (T.neg (T.add (b.vol i) (areaCoeff a hu i))) a.k)
    (T.add (T.nat i.val) T.one) (fun _ => by exact_mod_cast Nat.succ_ne_zero i.val)

theorem solve_rel (a : T.FrameRel f q) (b : T.LowRel g p) (hd : 2 ≤ d) :
    T.PosRel (solve f g) (solve q p) := by
  have u := partial_rel a b hd
  have d0 : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have d1 : (d:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  exact ⟨u.t,u.u,T.div (curl_rel a b u 1)
    (T.mul (T.mul (T.mul a.a a.k) (T.nat d)) (T.sub (T.nat d) T.one))
    (fun s => mul_ne_zero (mul_ne_zero (mul_ne_zero a.ha (a.hk s)) d0) d1),u.v⟩

end QSR.Integration.Transport.Bridge
