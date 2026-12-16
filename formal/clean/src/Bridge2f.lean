import Bound2f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

theorem dot_cast2f (u : MonW2e) (xs : NR2f) (v : MonW2e → ℕ) :
    formW2e u (fun m => (v m : ZMod 101)) (cast2f xs) = (dot2f u v xs : ZMod 101) := by
  induction xs with
  | nil =>
    change (0 : ZMod 101) = ((0:ℕ) : ZMod 101)
    simp
  | cons z xs ih =>
    change (z.1 : ZMod 101)*(v (u+z.2) : ZMod 101) +
      formW2e u (fun m => (v m : ZMod 101)) (cast2f xs) =
        ((z.1*v (u+z.2)+dot2f u v xs:ℕ): ZMod 101)
    rw [ih,Nat.cast_add,Nat.cast_mul]

theorem nohole2f (m : MonW2e) (h : holeW2e m) (j : ℕ) : dig2f (val2f m) j = 0 := by
  unfold holeW2e at h
  simp only [val2f,if_pos h,dig2f,Nat.zero_div,Nat.zero_mod]

theorem det_nonzero2f {n : ℕ} (col shift : Fin n → MonW2e) (rows : Fin n → ZRowW2e)
    (nr : Fin n → NR2f) (fit : testW2e col shift rows)
    (ev : ∀ i, cast2f (nr i) = specW2e phi2f (rows i))
    (mul : ∀ i j : Fin n, (dot2f (shift i) (fun m => dig2f (val2f m) j.val) (nr i) : ZMod 101) =
      if i.val=j.val then 1 else 0) : residueW2e col shift rows ≠ 0 := by
  let mat := phi2f.mapMatrix (squareW2e col shift rows)
  let inv : Matrix (Fin n) (Fin n) (ZMod 101) :=
    Matrix.of fun i j => (dig2f (val2f (col i)) j.val : ZMod 101)
  have right : mat * inv = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    let v : MonW2e → ZMod 101 := fun m => (dig2f (val2f m) j.val : ZMod 101)
    have vanish : ∀ m, holeW2e m → v m = 0 := by
      intro m hm
      simp only [v,nohole2f m hm,Nat.cast_zero]
    change (∑ k, phi2f (collectW2e (shift i) (col k) (rows i)) * v (col k)) = _
    rw [sumW2e phi2f v vanish col fit.1 (shift i) (rows i) (fit.2.2 i).2,← ev i]
    have eq := dot_cast2f (shift i) (nr i) (fun m => dig2f (val2f m) j.val)
    rw [mul i j] at eq
    simpa only [Fin.val_inj] using eq
  change mat.det ≠ 0
  intro bad
  have p := congrArg Matrix.det right
  rw [Matrix.det_mul,Matrix.det_one,bad,zero_mul] at p
  exact zero_ne_one p

end QSR.Integration.Ord.AxisField.Lower
