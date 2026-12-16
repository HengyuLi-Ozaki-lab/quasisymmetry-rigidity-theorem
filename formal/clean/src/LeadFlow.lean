import LeadSmooth

noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet
open scoped ContDiff

def up (y : Low) (z : Pair) (t : ℝ) : Low :=
  (y.1,y.2.1,y.2.2.1+t*z.1,y.2.2.2+t*z.2)

theorem vertical (c : Coeff) (y : Low) (z : Pair) (ha : c.a ≠ 0) (hk : k y ≠ 0) :
    fderiv ℝ (total c) y (0,0,z) = P c y*z.1 + Q c y*z.2 := by
  have w : up y z 0 = y := by simp [up]
  have a : HasDerivAt (fun t : ℝ => i y+t*z.1) z.1 0 := by
    simpa only [id,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const z.1).const_add (i y))
  have b : HasDerivAt (fun t : ℝ => f y+t*z.2) z.2 0 := by
    simpa only [id,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const z.2).const_add (f y))
  have du : HasDerivAt (up y z) (0,0,z) 0 :=
    (hasDerivAt_const 0 y.1).prodMk ((hasDerivAt_const 0 y.2.1).prodMk (a.prodMk b))
  have t := (sm_total ha hk).differentiableAt (by decide)
  rw [← w] at t
  have h := t.hasFDerivAt.comp_hasDerivAt 0 du
  rw [w] at h
  have d := ((a.const_mul (P c y)).const_add (reduced c y)).add (b.const_mul (Q c y))
  apply h.unique
  apply d.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t => principal c (up y z t) ha hk

theorem affine (c : Coeff) (x : Jet) (ha : c.a ≠ 0) (hk : k x.1 ≠ 0) :
    remainder c x.1 + fderiv ℝ (total c) x.1 (lowRate x) =
      P c x.1*x.2.1 + Q c x.1*x.2.2 + lowR c x.1 := by
  have e : lowRate x = shift x.1 + (0,0,x.2) := by simp [lowRate,shift]
  rw [e,map_add,vertical c x.1 x.2 ha hk,lowR]
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {c : Coeff}
variable (h : Ready u m) (s : ℝ)
include h

def vel (m : Mark Ω B Ψ) (F : Low → ℝ) (s : ℝ) :=
  fderiv ℝ F (low m s) (lowRate (jet m s))

theorem rate {F : Low → ℝ} (sm : ContDiffAt ℝ ∞ F (low m s)) :
    HasDerivAt (fun t => F (low m t)) (vel m F s) s :=
  (sm.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (chain_low h s)

theorem comboW (c : Coeff) :
    let y := low m s
    k y*vel m (v₀ c) s - 2/k y*vel m (u₂ c) s - 2*k y*j y*vel m (v₁ c) s =
    dw c y - d y*v₀ c y - 2*d y/k y^2*u₂ c y +
     2*(d y*j y+k y*e y)*v₁ c y := by
  have hk : k (low m s) ≠ 0 := (Pivot.positive h s).ne'
  obtain ⟨K,J,_,_⟩ := components h s
  have x := rate h s (sm_u₂ (c:=c) hk)
  have y := rate h s (sm_v₀ (c:=c) hk)
  have z := rate h s (sm_v₁ (c:=c) hk)
  have d := ((K.mul y).sub (((hasDerivAt_const s (2:ℝ)).div K hk).mul x)).sub
    (((K.const_mul 2).mul J).mul z)
  have w : (fun t => wc c (low m t)) = fun t => wb c (low m t) :=
    funext fun t => cancel c _ (Pivot.positive h t).ne'
  have e := dwb c h s
  rw [← w] at e
  have rel := d.unique e
  dsimp only
  rw [← rel]
  field_simp
  ring

theorem comboX (c : Coeff) :
    let y := low m s
    vel m (pre c) s =
    -vel m (u₁ c) s / k y + d y/k y^2*u₁ c y -
      (d y*j y+k y*e y)*v₀ c y - k y*j y*vel m (v₀ c) s := by
  have hk : k (low m s) ≠ 0 := (Pivot.positive h s).ne'
  obtain ⟨K,J,_,_⟩ := components h s
  have x := rate h s (sm_u₁ (c:=c) hk)
  have y := rate h s (sm_v₀ (c:=c) hk)
  have z := (x.neg.div K hk).sub ((K.mul J).mul y)
  have r := rate h s (sm_pre (c:=c) hk)
  dsimp only
  rw [r.unique z]
  field_simp
  ring

def middle (c : Coeff) (y : Low) := M c y / (2*c.a*k y)

theorem comboH (ha : c.a ≠ 0) :
    let y := low m s
    vel m (pre c) s + 2*k y*deriv (fun t => middle c (low m t)) s +
      2*(2*c.a*k y*j y-d y)*middle c y =
    vel m (total c) s + (2*c.a*j y-2*d y/k y)*M c y/c.a := by
  have hk : k (low m s) ≠ 0 := (Pivot.positive h s).ne'
  have K := (components h s).1
  have x := rate h s (sm_M (c:=c) hk)
  have y := rate h s (sm_pre (c:=c) hk)
  have t := rate h s (sm_total ha hk)
  have v := (x.add (y.const_mul c.a)).div_const c.a
  have w := x.div (K.const_mul (2*c.a)) (by simp [hk,ha])
  dsimp only
  rw [t.unique v,show deriv (fun t => middle c (low m t)) s = _ from w.deriv]
  unfold middle
  field_simp
  ring

end QSR.Integration.Ord.Lead
