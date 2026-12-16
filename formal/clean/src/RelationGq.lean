import HeightGq
noncomputable section
namespace QSR.Integration.LiveSx.Rings
open QSR.Target QSR.LocalJet Ord.AxisField.Lower.PackT
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {C : ℝ} (g : Rings m r C)
variable {σ : ℕ → ℝ}
noncomputable def wMove : Data :=
  (((Data.atom 2).power 2).mul ((Data.atom 0).inverse.power 4)).plus
    ((((Data.atom 3).mul ((Data.atom 0).inverse.power 2)).mul (Data.lit 2).inverse).neg)

noncomputable def conic : Data :=
  ((((Data.atom 1).power 2).plus ((Data.atom 2).mul (.atom 4))).plus
    (((Data.atom 3).mul ((Data.atom 0).inverse.power 2)).neg)).plus
    (((Data.atom 2).power 2).mul ((Data.atom 0).inverse.power 4))

theorem Fits.power {x : m.interval → ℝ} {p : Data}
    (f : Fits m r C σ x p) (n : ℕ) : Fits m r C σ (x^n) (p.power n) :=
  fun s => (f s).power n
theorem Fits.inv {x : m.interval → ℝ} {p : Data}
    (f : Fits m r C σ x p) : Fits m r C σ x⁻¹ p.inverse :=
  fun s => (f s).inverse (mul_ne_zero (m.k_pos r s).ne' m.a_ne)
theorem fits_k : Fits m r C σ (m.params r).k (.atom 0) := fun s => Correct.atom _ _
theorem fits_w : Fits m r C σ (w m r) (.atom 1) := fun s => Correct.atom _ _
theorem fits_a : Fits m r C σ (fun _ => m.a) (.atom 2) := fun s => Correct.atom _ _
theorem fits_C : Fits m r C σ (fun _ => C) (.atom 3) := fun s => Correct.atom _ _
theorem fits_b (sb : σ 4=m.b) : Fits m r C σ (fun _ => m.b) (.atom 4) := by
  rw [←sb]
  exact fun s => Correct.atom _ _
theorem fits_num (n : ℕ) : Fits m r C σ (fun _ => (n:ℝ)) (.lit n) := fun s => Correct.lit _ n

include g
theorem fits_move : Fits m r C σ ((m.params r).D (w m r)) wMove := by
  have eq : (m.params r).D (w m r)=
      (fun _ => m.a)^2*((m.params r).k)⁻¹^4 -
        (fun _ => C)*((m.params r).k)⁻¹^2*(fun _ => ((2:ℕ):ℝ))⁻¹ := by
    delta w; rw [g.dw]
    ext s
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Pi.inv_apply,Nat.cast_ofNat]
    ring
  rw [eq]
  exact ((fits_a.power 2).mul (fits_k.inv.power 4)).sub
    ((fits_C.mul (fits_k.inv.power 2)).mul (fits_num 2).inv)
theorem fits_conic (sb : σ 4=m.b) : Fits m r C σ 0 conic := by
  have eq : (w m r)^2+(fun _ => m.a)*(fun _ => m.b)-
      (fun _ => C)*((m.params r).k)⁻¹^2+
      (fun _ => m.a)^2*((m.params r).k)⁻¹^4=0 := by
    delta w; rw [g.w2]
    ext s
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Pi.inv_apply,Pi.add_apply,Pi.neg_apply,
      Pi.zero_apply]
    ring
  rw [←eq]
  exact (((fits_w.power 2).add (fits_a.mul (fits_b sb))).sub
    (fits_C.mul (fits_k.inv.power 2))).add ((fits_a.power 2).mul (fits_k.inv.power 4))

end QSR.Integration.LiveSx.Rings
