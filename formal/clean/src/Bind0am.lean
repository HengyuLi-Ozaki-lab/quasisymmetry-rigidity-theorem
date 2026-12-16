import Seeds0am
import Labels0am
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

noncomputable def coeff (t : Tape (m.params r) l) (α : ℝ) (j : ℕ) : ℝ :=
  if j=4 then m.b else if j=5 then m.lam else if j=8 then r.p₂ 2 else
  if j=10 then lon t 2 0 else
  if j=11 then t.U 2 0 else
  if j=12 then lon t 2 1 else
  if j=13 then t.U 2 1 else
  if j=14 then lon t 2 2 else
  if j=15 then t.U 2 2 else
  if j=16 then rad t 3 0 else
  if j=17 then t.W 3 0 else
  if j=18 then rad t 3 1 else
  if j=19 then lon t 3 0 else
  if j=20 then t.W 3 1 else
  if j=21 then rad t 3 2 else
  if j=22 then lon t 3 1 else
  if j=23 then t.W 3 2 else
  if j=24 then rad t 3 3 else
  if j=25 then lon t 3 2 else
  if j=26 then t.W 3 3 else
  if j=27 then lon t 3 3 else
  if j=28 then t.U 3 2 else
  if j=29 then t.U 3 1 else
  if j=30 then target t α 3 1 else
  if j=31 then t.U 3 0 else
  if j=32 then t.U 3 3 else
  if j=33 then rad t 4 0 else
  if j=34 then t.W 4 0 else
  if j=35 then rad t 4 1 else
  if j=36 then lon t 4 0 else
  if j=37 then t.W 4 1 else
  if j=38 then rad t 4 2 else
  if j=39 then lon t 4 1 else
  if j=40 then t.W 4 2 else
  if j=41 then rad t 4 3 else
  if j=42 then lon t 4 2 else
  if j=43 then t.W 4 3 else
  if j=44 then rad t 4 4 else
  if j=45 then lon t 4 3 else
  if j=46 then t.W 4 4 else
  if j=47 then lon t 4 4 else
  0

noncomputable def work (g : Rings m r C) (rec : Record m r t α F V Z) : Job :=
  ⟨Ω,B,Ψ,m,r,l,t,α,F,V,Z,rec,C,g,coeff t α,rfl⟩

theorem fp (t : Tape (m.params r) l) (α : ℝ) :
    Fits m r C (coeff t α) (fun _ => r.p₂ 2) (.atom 8) :=
  fun _ => Correct.atom _ _
theorem lon20 (t : Tape (m.params r) l) (α : ℝ) :
    Fits m r C (coeff t α) (fun _ => lon t 2 0) (.atom 10) :=
  fun _ => Correct.atom _ _
theorem lon22 (t : Tape (m.params r) l) (α : ℝ) :
    Fits m r C (coeff t α) (fun _ => lon t 2 2) (.atom 14) :=
  fun _ => Correct.atom _ _

variable (g : Rings m r C) (rec : Record m r t α F V Z)

theorem has_flux10 : (work g rec).Has zflux10 := by
  change g.Hold (coeff t α) (fun _ => t.W 1 0) zflux10.frame
  rw [flux10 t]
  exact rigid g (coeff t α) _ zflux10.frame.hi zflux10.frame.base (by decide +kernel) fone

theorem has_pos100 : (work g rec).Has zpos100 := by
  have e : zpos100.slot.val t α F V Z=(0 : m.interval → ℝ) := by
    funext s
    change (F s 1 0).1=0
    rw [rec.left s]
  change g.Hold (coeff t α) (zpos100.slot.val t α F V Z) zpos100.frame
  rw [e]
  exact exact_zero g _

theorem has_k : (work g rec).Has zk := by
  exact rigid g (coeff t α) _ zk.frame.hi zk.frame.base (by decide +kernel) fits_k

theorem has_pos101 : (work g rec).Has zpos101 := by
  have e : zpos101.slot.val t α F V Z=((m.params r).k)⁻¹ := by
    funext s
    change (F s 1 0).2.1=((m.params r).k s)⁻¹
    rw [rec.left s]
    simp [one_div]
  change g.Hold (coeff t α) (zpos101.slot.val t α F V Z) zpos101.frame
  rw [e]
  exact rigid g (coeff t α) _ zpos101.frame.hi zpos101.frame.base (by decide +kernel) fits_k.inv

theorem has_flux20 (d : r.p₂ 0 - m.b*r.p₂ 2/m.a=1) : (work g rec).Has zflux20 := by
  change g.Hold (coeff t α) (fun _ => t.W 2 0) zflux20.frame
  rw [fl20 t d]
  exact rigid g (coeff t α) _ zflux20.frame.hi zflux20.frame.base (by decide +kernel) ((lon20 t α).add (fone.add (((fits_b rfl).mul (fp t α)).mul fits_a.inv)))

theorem has_radial20 : (work g rec).Has zradial20 := by
  change g.Hold (coeff t α) (fun _ => rad t 2 0) zradial20.frame
  rw [radial2 rec 0]
  exact exact_zero g _

theorem has_b : (work g rec).Has zb := by
  exact rigid g (coeff t α) _ zb.frame.hi zb.frame.base (by decide +kernel) (fits_b rfl)

theorem has_pos110 : (work g rec).Has zpos110 := by
  have e : zpos110.slot.val t α F V Z=(0 : m.interval → ℝ) := by
    funext s
    change (F s 1 1).1=0
    rw [rec.right s]
  change g.Hold (coeff t α) (zpos110.slot.val t α F V Z) zpos110.frame
  rw [e]
  exact exact_zero g _

theorem has_tau : (work g rec).Has ztau := by
  exact torsion g (coeff t α) rfl

theorem has_pos102 : (work g rec).Has zpos102 := by
  have e : zpos102.slot.val t α F V Z=(fun s => (m.params r).k s*(m.params r).S s) := by
    funext s
    change (F s 1 0).2.2=(m.params r).k s*(m.params r).S s
    rw [rec.left s]
  change g.Hold (coeff t α) (zpos102.slot.val t α F V Z) zpos102.frame
  rw [e]
  exact shear g (coeff t α)

theorem has_pos111 : (work g rec).Has zpos111 := by
  have e : zpos111.slot.val t α F V Z=(0 : m.interval → ℝ) := by
    funext s
    change (F s 1 1).2.1=0
    rw [rec.right s]
  change g.Hold (coeff t α) (zpos111.slot.val t α F V Z) zpos111.frame
  rw [e]
  exact exact_zero g _

theorem has_pos112 : (work g rec).Has zpos112 := by
  have e : zpos112.slot.val t α F V Z=(m.params r).k := by
    funext s
    change (F s 1 1).2.2=(m.params r).k s
    rw [rec.right s]
  change g.Hold (coeff t α) (zpos112.slot.val t α F V Z) zpos112.frame
  rw [e]
  exact rigid g (coeff t α) _ zpos112.frame.hi zpos112.frame.base (by decide +kernel) fits_k

theorem has_ik : (work g rec).Has zik := by
  exact rigid g (coeff t α) _ zik.frame.hi zik.frame.base (by decide +kernel) fits_k.inv

theorem has_radial21 : (work g rec).Has zradial21 := by
  change g.Hold (coeff t α) (fun _ => rad t 2 1) zradial21.frame
  rw [radial2 rec 1]
  exact exact_zero g _

theorem has_flux11 : (work g rec).Has zflux11 := by
  change g.Hold (coeff t α) (fun _ => t.W 1 1) zflux11.frame
  rw [flux11 t]
  exact exact_zero g _

theorem has_a : (work g rec).Has za := by
  exact rigid g (coeff t α) _ za.frame.hi za.frame.base (by decide +kernel) fits_a

theorem has_mass10 : (work g rec).Has zmass10 := by
  change g.Hold (coeff t α) (fun _ => t.U 1 0) zmass10.frame
  rw [mass10 t]
  exact rigid g (coeff t α) _ zmass10.frame.hi zmass10.frame.base (by decide +kernel) fone.neg

theorem has_flux21 (q : r.p₂ 1=0) : (work g rec).Has zflux21 := by
  change g.Hold (coeff t α) (fun _ => t.W 2 1) zflux21.frame
  rw [fl21 t q]
  exact assigned g (coeff t α) 12 (by decide) (by decide +kernel)

theorem has_radial22 : (work g rec).Has zradial22 := by
  change g.Hold (coeff t α) (fun _ => rad t 2 2) zradial22.frame
  rw [radial2 rec 2]
  exact exact_zero g _

theorem has_mass11 : (work g rec).Has zmass11 := by
  change g.Hold (coeff t α) (fun _ => t.U 1 1) zmass11.frame
  rw [mass11 t]
  exact exact_zero g _

theorem has_ia : (work g rec).Has zia := by
  exact rigid g (coeff t α) _ zia.frame.hi zia.frame.base (by decide +kernel) fits_a.inv

theorem has_kS : (work g rec).Has zkS := by
  exact shear g (coeff t α)

theorem has_flux22 : (work g rec).Has zflux22 := by
  change g.Hold (coeff t α) (fun _ => t.W 2 2) zflux22.frame
  rw [fl22 t]
  exact rigid g (coeff t α) _ zflux22.frame.hi zflux22.frame.base (by decide +kernel) ((lon22 t α).add (fp t α))

theorem has_rot21 : (work g rec).Has zrot21 := by
  change g.Hold (coeff t α) (fun _ => target t α 2 1) zrot21.frame
  rw [rot21 t α]
  exact exact_zero g _

end Seeds

end QSR.Integration.LiveSx.StepGp.UpperGr
