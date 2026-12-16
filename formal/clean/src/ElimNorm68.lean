import ElimCenter68
import ElimMap68

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 38000000
set_option maxRecDepth 9000

/-! Elimination at a second center. The pole scale is arbitrary.
Each Cramer determinant is 14 in the residue field. -/
theorem elim_normalized68 {F : Type} [Field F] [Algebra ℂ F]
    {O : ValuationSubring F} (lo : ConstantsIn O)
    {c u x y dx dy ddy : F} (hc : Reduces O c 0) (hu : Reduces O u (-7/40))
    (a : A68 c 1 u x y dx dy ddy = 0)
    (r : R68 c 1 u x y dx dy ddy = 0)
    (da : DA68 c 1 u x y dx dy ddy = 0)
    (dda : DDA68 c 1 u x y dx dy ddy = 0)
    (dr : DR68 c 1 u x y dx dy ddy = 0)
    (g : G68 c 1 u x y dx dy ddy = 0) : False := by
  letI : CharZero (ResidueField O) := lo.characteristic
  have num (n : ℕ) : Reduces O n n := by
    simpa only [map_natCast] using lo.specialize (n:ℂ)
  have r5 : Reduces O 5 5 := num 5
  have r10 : Reduces O 10 10 := num 10
  have r13 : Reduces O 13 13 := num 13
  have hy : Reduces O y (1/4) := by
    have h := ((hc.add (r10.mul hu)).add r5).div r13 (by norm_num)
    have eq : (c+10*u+5)/13 = y := by
      apply (div_eq_iff (r13.nonzero (by norm_num))).mpr
      unfold A68 at a
      linear_combination a
    rw [eq] at h
    convert h using 1
    norm_num
  have z := Reduces.zero O
  have o := Reduces.one O
  have hr := elim_red_R68 hc o hu z hy z z z
  have hda := elim_red_DA68 hc o hu z hy z z z
  obtain ⟨X,Y⟩ := elim_pair68 (x:=x) (z:=dy) num hu hy hr hda (by
    unfold R68 at r ⊢
    linear_combination r) (by
    unfold DA68 at da ⊢
    linear_combination da)
  have hx : Reduces O x (-21/40) := by
    convert X using 1
    norm_num [R68,DA68]
  have hdy : Reduces O dy (-41/80) := by
    convert Y using 1
    norm_num [R68]
  have hdr := elim_red_DR68 hc o hu hx hy z hdy z
  have hdda := elim_red_DDA68 hc o hu hx hy z hdy z
  obtain ⟨XX,YY⟩ := elim_pair68 (x:=dx) (z:=ddy) num hu hy hdr hdda (by
    unfold DR68 at dr ⊢
    linear_combination dr) (by
    unfold DDA68 at dda ⊢
    linear_combination dda)
  have hdx : Reduces O dx (3461/800) := by
    convert XX using 1
    norm_num [DR68,DDA68]
  have hddy : Reduces O ddy (1261/800) := by
    convert YY using 1
    norm_num [DR68]
  have hg := elim_red_G68 hc o hu hx hy hdx hdy hddy
  rw [g] at hg
  have bad := hg.unique z
  norm_num [G68] at bad

end QSR.Integration.Ord.AxisField.Lower
