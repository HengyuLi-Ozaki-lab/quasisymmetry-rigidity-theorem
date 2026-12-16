import Raw0ax
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Series0ax
open PackT Taylor0av First0aw Labels0au
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]
set_option linter.unusedSectionVars false
variable [CharZero E]
variable {l v w t σ : ℕ→E} {ξ : E} {d : Vec}

def Under (σ : ℕ→E) (d : Vec) : Prop := ∀ i, PackT.Correct σ (σ i) (d i)

theorem base (σ : ℕ→E) : Under σ PackT.Data.atom := PackT.Correct.atom _

theorem basis_ne (h : Initial l v w t ξ) : basis (center l v w t ξ)≠0 :=
  mul_ne_zero h.nw h.na

theorem readLabel (h : Initial l v w t ξ)
    (i : ℕ) (lo : 2 ≤ i) (hi : i≤16) : ev (center l v w t ξ) (ccode i)=l i := by
  have b : -2*(w 0)^2/l 2=l 3 := by
    apply (div_eq_iff h.na).mpr
    linear_combination -h.quad
  interval_cases i
  · rfl
  · exact b
  · rfl
  · rfl
  · change (5*ξ-22)/12+(-2*(w 0)^2/l 2)*(l 4)/2=l 6
    rw [b,h.p0]
  · exact h.q0.symm
  · change (-(l 2)^2*((ξ-11)/3+(-2*(w 0)^2/l 2)*(l 4)/2))/(2*(w 0)^2)=l 8
    rw [b,← h.r2]
    apply (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ h.nw))).mpr
    have a := h.na
    field_simp
    linear_combination -(l 2)*(l 8)*h.quad
  · rfl
  · rfl
  · rfl
  · rfl
  · change 3*l 10+(-2*(w 0)^2/l 2)/l 2*l 15=l 13
    rw [b]
    linear_combination -h.f1
  · rfl
  · rfl
  · rfl

theorem rawL_ok (h : Initial l v w t ξ) (u : Under (center l v w t ξ) d) :
    ∀ i, 2 ≤ i → i ≤16 → PackT.Correct (center l v w t ξ) (l i) (rawL d i) := by
  intro i lo hi
  have q := run_correct (τ:=center l v w t ξ) (basis_ne h) u (ccode i)
  rw [readLabel h i lo hi] at q
  exact q

theorem rawV_ok (h : Initial l v w t ξ) (u : Under (center l v w t ξ) d) :
    Fit (center l v w t ξ) v (rawV d) := by
  intro i
  rw [rawV]
  split_ifs with a b c e
  · rw [a,h.start];simpa only [Nat.cast_one] using PackT.Correct.lit (center l v w t ξ) 1
  · rw [b,h.v1];exact lit_z _
  · subst i
    have q := run_correct (τ:=center l v w t ξ) (basis_ne h) u
      (.div (.mul (.neg (.lit 3)) (.atom 1)) (.lit 2))
    have id : ev (center l v w t ξ) (.div (.mul (.neg (.lit 3)) (.atom 1)) (.lit 2)) =
        v 2 := by
      change -3*(-2*v 2/3)/2=v 2
      ring
    rw [id] at q
    exact q
  · have id : center l v w t ξ (i+13)=v i := by
      unfold center
      repeat first | rw [if_neg (by omega)] | rw [if_pos (by omega)]
      rw [Nat.add_sub_cancel]
    rw [← id];exact u (i+13)
  · intro hs;exact False.elim (Bool.false_ne_true hs)

theorem rawW_ok (h : Initial l v w t ξ) (u : Under (center l v w t ξ) d) :
    Fit (center l v w t ξ) w (rawW d) := by
  intro i
  rw [rawW]
  split
  · next e => subst i;exact u 0
  have id : center l v w t ξ (i+30)=w i := by
    unfold center
    repeat rw [if_neg (by omega)]
    rw [Nat.add_sub_cancel]
  rw [← id];exact u (i+30)

theorem rawT_ok (h : Initial l v w t ξ) (u : Under (center l v w t ξ) d) :
    Fit (center l v w t ξ) t (rawT d) := by
  intro i
  rw [rawT]
  split_ifs with a b c e f
  · subst i;exact u 13
  · rw [b,h.t1];exact lit_z _
  · subst i;exact u 14
  · subst i;exact u 15
  · have id : center l v w t ξ (i+20)=t i := by
      unfold center
      repeat first | rw [if_neg (by omega)] | rw [if_pos (by omega)]
      rw [Nat.add_sub_cancel]
    rw [← id];exact u (i+20)
  · intro hs;exact False.elim (Bool.false_ne_true hs)

structure Valid (σ : ℕ→E) (d : Vec) : Prop where
  B : ∀ i, PackT.Correct σ 0 (useB d i)
  R : ∀ i, PackT.Correct σ 0 (useR d i)
  H : ∀ i, PackT.Correct σ 0 (useH d i)
  J : ∀ i, PackT.Correct σ 0 (useJ d i)

theorem readAll (h : Initial l v w t ξ) (u : Under (center l v w t ξ) d) :
    Valid (center l v w t ξ) d := by
  have nz := basis_ne h
  have l0 := rawL_ok h u
  have v0 := rawV_ok h u
  have w0 := rawW_ok h u
  have t0 := rawT_ok h u
  have f := evaluate_ok nz (at_slot nz l0 v0 w0 t0)
  have zb := shear_ok nz l0 v0 w0 t0
  have zr := f (Scale0at.assemble Scale0at.rowRParts)
  have yh := f (Scale0at.assemble Scale0at.rowHParts)
  have xj := f (Scale0at.assemble Scale0at.rowJParts)
  rw [h.dw] at zb
  rw [h.rr] at zr
  rw [h.rh] at yh
  rw [h.rj] at xj
  exact ⟨zb,zr,yh,xj⟩

end QSR.Integration.Ord.AxisField.Lower.Series0ax
