import BaseGr
noncomputable section
namespace QSR.Integration.LiveSx.StepGp.UpperGr
open QSR.Target QSR.LocalJet QSR.Physical QSR.Projection QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor
open Ord.Lead.Perm.Body (Jets)
open Ord.Lead.Perm.Body.Step (Tape)
open Ord.AxisField.Lower.PackT Rings
set_option maxHeartbeats 20000000
set_option maxRecDepth 25000
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {r : Remaining} {l : Fin 5 → ℝ} {t : Tape (m.params r) l}
  {α : ℝ} {F V Z : m.interval → Jets} {C : ℝ}
namespace Seeds

theorem fzero {σ : ℕ → ℝ} : Fits m r C σ 0 (.lit 0) := by
  simpa [Nat.cast_zero] using (fits_num (m:=m) (r:=r) (C:=C) (σ:=σ) 0)
theorem fone {σ : ℕ → ℝ} : Fits m r C σ 1 (.lit 1) := by
  simpa [Nat.cast_one] using (fits_num (m:=m) (r:=r) (C:=C) (σ:=σ) 1)

variable (g : Rings m r C) (σ : ℕ → ℝ)
theorem rigid (x : m.interval → ℝ) (d : ℤ) (p : Data)
    (ok : (Rings.Frame.mk d (-100) p (.lit 0)).valid=true) (f : Fits m r C σ x p) :
    g.Hold σ x ⟨d,-100,p,.lit 0⟩ := by
  apply And.intro ok
  have hp := (verify_ok (Frame.checked ok).2.1.1).1
  have hz := (fzero (m:=m) (r:=r) (C:=C) (σ:=σ)).to_point (by decide +kernel)
  change g.Bound _ (x-(point m r C σ p+point m r C σ (.lit 0)*w m r))
  rw [f.to_point hp,hz,zero_mul,add_zero,sub_self]
  exact Bound.zero _ _

theorem exact_zero : g.Hold σ 0 ⟨-100,-100,.lit 0,.lit 0⟩ :=
  rigid g σ 0 _ _ (by decide +kernel) fzero

theorem slack (x : ℝ) : g.Hold σ (fun _ => x) ⟨0,0,.lit 0,.lit 0⟩ := by
  apply And.intro (by decide +kernel)
  have hz := (fzero (m:=m) (r:=r) (C:=C) (σ:=σ)).to_point (by decide +kernel)
  change g.Bound 0 ((fun _ => x)-(point m r C σ (.lit 0)+point m r C σ (.lit 0)*w m r))
  rw [hz,zero_mul,add_zero,sub_zero]
  exact Bound.const _ _

theorem assigned (j : ℕ) (hj : 4≤j) (ok : (Rings.Frame.mk 0 (-100) (.atom j) (.lit 0)).valid=true) :
    g.Hold σ (fun _ => σ j) ⟨0,-100,.atom j,.lit 0⟩ := by
  apply rigid _ _ _ _ _ ok
  intro s
  have eq : sigma m r C σ s j=σ j := by
    simp [sigma,rho,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,show j≠3 by omega]
  change Correct (sigma m r C σ s) (σ j) _
  rw [←eq]
  exact Correct.atom _ _

theorem shear : g.Hold σ (fun s => (m.params r).k s*(m.params r).S s)
    ⟨1,-100,.lit 0,(Data.atom 0).mul (Data.atom 2).inverse⟩ := by
  apply And.intro (by decide +kernel)
  have hz := (fzero (m:=m) (r:=r) (C:=C) (σ:=σ)).to_point (by decide +kernel)
  have h := ((fits_k (m:=m) (r:=r) (C:=C) (σ:=σ)).mul fits_a.inv).to_point (by decide +kernel)
  change g.Bound (-100) (_-(point m r C σ (.lit 0)+point m r C σ
    ((Data.atom 0).mul (Data.atom 2).inverse)*w m r))
  rw [hz,h,zero_add]
  have eq : (m.params r).k*(fun _ => m.a)⁻¹*w m r=
      fun s => (m.params r).k s*(m.params r).S s := by
    funext s
    simp only [w,Pi.mul_apply,Pi.inv_apply]
    field_simp [m.a_ne]
    ring
  rw [eq,sub_self]
  exact Bound.zero _ _

theorem torsion (h : σ 5=m.lam) : g.Hold σ (m.params r).τ ztau.frame := by
  have fl : Fits m r C σ (fun _ => m.lam) (.atom 5) := by
    rw [←h]
    exact fun _ => Correct.atom _ _
  apply rigid g σ _ 0 ztau.frame.base (by decide +kernel)
  have eq : (m.params r).τ=(fun _ => m.lam)*(fun _ => ((2:ℕ):ℝ))⁻¹+
      -((fun _ => C)*(fun _ => m.a)⁻¹*(fun _ => ((4:ℕ):ℝ))⁻¹)+
      -((fun _ => m.a)*((m.params r).k)⁻¹^2*(fun _ => ((2:ℕ):ℝ))⁻¹) := by
    rw [g.tau]
    funext s
    simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Pi.mul_apply,Pi.inv_apply,
      Pi.pow_apply,Nat.cast_ofNat,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [eq]
  exact ((fl.mul (fits_num 2).inv).add ((fits_C.mul fits_a.inv).mul (fits_num 4).inv).neg).add
    ((fits_a.mul (fits_k.inv.power 2)).mul (fits_num 2).inv).neg

end Seeds
end QSR.Integration.LiveSx.StepGp.UpperGr
