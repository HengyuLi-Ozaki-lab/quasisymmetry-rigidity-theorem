import QSR.Release2.front_coordinates.invariant_periodic
import QSR.Release2.front_coordinates.periodic_sampling

noncomputable section
namespace QSR.FrontInvariant
open QSR.Target QSR.LocalJet QSR.FrontMark QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.TokamakTaylor QSR.CircleElimination QSR.FrontCoordinates QSR.TransverseFlux
open QSR.FrontPeriodic Matrix Set Filter Function Metric
open scoped Topology ContDiff Interval

def radialCoefficient (E : Cyl→V) (S : Scalar) (a o : V) (q : Cyl) := radial E S q/killTheta E a o q
def pressureCoefficient (E : Cyl→V) (S : Scalar) (a o : V) (q : Cyl) := pressure E S q/killTheta E a o q

private theorem translated {Z : Type*} {G : Cyl→Z} (per : ∀ w : Plane, Periodic (fun t => G (t,w)) 1) :
    (fun z : Cyl => G (z+((1,0):Cyl)))=G := by
  funext ⟨t,w⟩
  simpa only [Prod.mk_add_mk,add_zero] using per w t

private theorem evolution {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {G : Cyl→Z}
    (per : ∀ w : Plane, Periodic (fun t => G (t,w)) 1) (w : Plane) :
    Periodic (fun t => fderiv ℝ G (t,w)) 1 := by
  intro t
  have d := fderiv_comp_add_right (𝕜:=ℝ) (f:=G) (x:=(t,w)) ((1,0):Cyl)
  rw [translated per] at d
  simpa only [Prod.mk_add_mk,add_zero] using d.symm

theorem invariant_rows_periodic (F : Cyl→V) (H : ℝ→ℝ) (S : Scalar) (a o : V) (w : Plane) :
    let E := periodicPosition F H
    Periodic (fun t => radialCoefficient E S a o (t,w)) 1 ∧
    Periodic (fun t => pressureCoefficient E S a o (t,w)) 1 ∧ Periodic (fun t => S (E (t,w))) 1 := by
  intro E
  have ep (w : Plane) : Periodic (fun t => E (t,w)) 1 := fun t => by
    change F ((toIcoMod zero_lt_one 0 (t+1))*H w.1,w)=F ((toIcoMod zero_lt_one 0 t)*H w.1,w)
    rw [toIcoMod_add_right]
  have sp (w : Plane) : Periodic (fun t => (S ∘ E) (t,w)) 1 := fun t => congrArg S (ep w t)
  have dk := evolution ep w
  have ds := evolution sp w
  have kp : Periodic (fun t => killTheta E a o (t,w)) 1 := fun t => by simp only [killTheta,dk t,ep w t]
  exact ⟨fun t => by simp only [radialCoefficient,radial,ds t,kp t],
    fun t => by simp only [pressureCoefficient,pressure,ds t,kp t],sp w⟩

/-- Both fixed coefficients are genuine jointly smooth periodic rows in the absolute
labels (total pressure, flux) used by the family estimates. -/
def coefficientLoops {F : Cyl→V} {H : ℝ→ℝ} {S : Scalar} {a o : V} {b ε : ℝ}
    (frame : PeriodicFrame (periodicPosition F H) S a o b ε) (r₀ l₀ : ℝ) :
    let I := Ioo (l₀-b) (l₀+b)
    let J := Ioo (r₀-b) (r₀+b)
    {A : LocalLoop 1 I J // ∀ p, A.val p=radialCoefficient (periodicPosition F H) S a o (coordinates r₀ l₀ p)} ×
    {D : LocalLoop 1 I J // ∀ p, D.val p=pressureCoefficient (periodicPosition F H) S a o (coordinates r₀ l₀ p)} := by
  let E := periodicPosition F H
  have disk {p : Three} (hp : p∈strip (Ioo (l₀-b) (l₀+b)) (Ioo (r₀-b) (r₀+b))) :
      (coordinates r₀ l₀ p).2∈ball (0:Plane) b := centered_open_rectangle (p:=(p.1,p.2.1)) hp
  let pos := coordinates r₀ l₀
  refine ⟨⟨⟨fun p => radialCoefficient E S a o (pos p),?_,?_⟩,fun _ => rfl⟩,
    ⟨⟨fun p => pressureCoefficient E S a o (pos p),?_,?_⟩,fun _ => rfl⟩⟩
  · intro p hp
    have j := frame.smooth (pos p) (disk hp)
    exact ((j.2.1.div j.1 (frame.nonzero _ (disk hp)).1).comp p (coordinates_smooth r₀ l₀).contDiffAt)
  · intro l _ r _; exact (invariant_rows_periodic F H S a o (r-r₀,l-l₀)).1
  · intro p hp
    have j := frame.smooth (pos p) (disk hp)
    exact ((j.2.2.div j.1 (frame.nonzero _ (disk hp)).1).comp p (coordinates_smooth r₀ l₀).contDiffAt)
  · intro l _ r _; exact (invariant_rows_periodic F H S a o (r-r₀,l-l₀)).2.1

/-- The three coefficient equations of the mean-frame constructor, plus the magnetic
decomposition, on an actual fixed-pressure slice in the original absolute flux label. -/
theorem pressure_slice_frame_equations {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) {y : V}
    {J : Set ℝ} {r : ℝ} {H : ℝ→ℝ} {F : Cyl→V} (ch : ActualChart Ω B u p ψ y J r H F)
    {a o : V} {c d b ε : ℝ} (br : b≤r) (frame : PeriodicFrame (periodicPosition F H) (invariant a o c d) a o b ε)
    {l : ℝ} {q : ℝ×ℝ} (hw : (q.1-ψ y,l)∈ball (0:Plane) b) :
    let E := periodicPosition F H
    let S := invariant a o c d
    let v := (q.2,q.1-ψ y,l)
    let x := pressureSlice F H (ψ y) l
    let Xr := fderiv ℝ x q (1,0)
    let Xt := fderiv ℝ x q (0,1)
    let Xl := deriv (fun v => pressureSlice F H (ψ y) v q) l
    K a o (x q)=act (K a o) ψ (x q) • Xr+act (K a o) (totalPressure p B) (x q) • Xl+killTheta E a o v • Xt ∧
    fderiv ℝ S (x q) Xr=killTheta E a o v*radialCoefficient E S a o v ∧
    fderiv ℝ S (x q) Xl=killTheta E a o v*pressureCoefficient E S a o v ∧
    B (x q)=sectionSpeed F B v.2 • Xl+(normComponents F H B v.2).1 • Xt := by
  intro E S v x Xr Xt Xl
  have m : v.2∈ball (0:Plane) r := ball_subset_ball br hw
  have row := actual_rotation_components (a:=a) (o:=o) dom eq qs ch (q:=v) m
  have data := ch.periodic_fields dom eq qs (q:=v) m
  have dE := data.2.1.differentiableAt (by simp)
  let M := fderiv ℝ E v
  have da := (hasFDerivAt_snd (𝕜:=ℝ) (p:=q)).prodMk (((hasFDerivAt_fst (𝕜:=ℝ) (p:=q)).sub_const (ψ y)).prodMk (hasFDerivAt_const (𝕜:=ℝ) l q))
  have ds := dE.hasFDerivAt.comp q da
  have rg : Xr=M (0,1,0) := by
    change fderiv ℝ (E ∘ fun w : ℝ×ℝ => (w.2,w.1-ψ y,l)) q (1,0)=_
    rw [ds.fderiv]; rfl
  have th : Xt=M (1,0,0) := by
    change fderiv ℝ (E ∘ fun w : ℝ×ℝ => (w.2,w.1-ψ y,l)) q (0,1)=_
    rw [ds.fderiv]; rfl
  have pa := (hasDerivAt_const l q.2).prodMk ((hasDerivAt_const l (q.1-ψ y)).prodMk (hasDerivAt_id l))
  have ll : Xl=M (0,0,1) := (dE.hasFDerivAt.comp_hasDerivAt l pa).deriv
  have kn := (frame.nonzero v hw).1
  have sD : DifferentiableAt ℝ S (E v) := (invariant_smooth ..).differentiable (by simp) _
  rw [rg,th,ll]
  refine ⟨row.2,?_,?_,?_⟩
  · change _=killTheta E a o v*(fderiv ℝ (S ∘ E) v (0,1,0)/killTheta E a o v)
    rw [fderiv_comp v sD dE,mul_comm (killTheta E a o v),div_mul_cancel₀ _ kn]
    rfl
  · change _=killTheta E a o v*(fderiv ℝ (S ∘ E) v (0,0,1)/killTheta E a o v)
    rw [fderiv_comp v sD dE,mul_comm (killTheta E a o v),div_mul_cancel₀ _ kn]
    rfl
  · let bvec := normComponents F H B v.2
    have g := (ch.raw_components dom eq qs m).1
    change bvec.2=(0,sectionSpeed F B v.2) at g
    have three : bvec=sectionSpeed F B v.2 • ((0,0,1):Cyl)+bvec.1 • ((1,0,0):Cyl) :=
      Prod.ext (by simp) (by simpa using g)
    have dp := data.2.2.2.1
    change M bvec=B (x q) at dp
    rw [three,map_add,map_smul,map_smul] at dp
    exact dp.symm

#print axioms coefficientLoops
#print axioms pressure_slice_frame_equations
end QSR.FrontInvariant
