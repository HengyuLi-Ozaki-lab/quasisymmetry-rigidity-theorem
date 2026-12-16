import QSR.Release2.front_coordinates.transverse_coefficients
import QSR.Release2.front_coordinates.periodic_chart

/-! Full-angle transverse rows and the fixed-pressure physical slice. -/
noncomputable section
namespace QSR.FrontCoordinates
open QSR.Target QSR.LocalJet QSR.FrontMark QSR.RotationVariation QSR.FluxTransport
open QSR.TransverseFlux QSR.TokamakTaylor Matrix Set Filter Metric Function
open scoped Topology ContDiff

def periodicPosition (F : Cyl→V) (H : ℝ→ℝ) := QSR.FrontPeriodic.lift (normalized F H)

def pressureSlice (F : Cyl→V) (H : ℝ→ℝ) (ψ₀ l : ℝ) (q : ℝ×ℝ) : V :=
  periodicPosition F H (q.2,q.1-ψ₀,l)

private theorem wrapped_derivative {F : Cyl→V} (q : Cyl) :
    let s := toIcoMod (p:=(1:ℝ)) zero_lt_one 0 q.1
    fderiv ℝ (QSR.FrontPeriodic.lift F) q=fderiv ℝ (QSR.FrontPeriodic.lift F) (s,q.2) := by
  let k := toIcoDiv (p:=(1:ℝ)) zero_lt_one 0 q.1
  let shift : Cyl := (-(k • (1:ℝ)),0)
  let E := QSR.FrontPeriodic.lift F
  have same : (fun p : Cyl => E (p+shift))=E := by
    funext p
    change F (toIcoMod zero_lt_one 0 (p.1+ -(k • (1:ℝ))),p.2+0)=_
    rw [←sub_eq_add_neg,toIcoMod_sub_zsmul,add_zero]
    rfl
  have der := fderiv_comp_add_right (𝕜:=ℝ) (f:=E) (x:=q) shift
  rw [same] at der
  have loc : q+shift=(toIcoMod zero_lt_one 0 q.1,q.2) := by
    apply Prod.ext
    · change q.1+ -(k • (1:ℝ))=q.1-k • 1
      abel
    · exact add_zero _
  rw [loc] at der
  exact der

namespace ActualChart
variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ} {H : ℝ→ℝ} {F : Cyl→V}
variable (ch : ActualChart Ω B u p ψ y J r H F)
include ch

/-- In the actual periodic lift every label and both entire vector push-forwards
retain their values at all real angles, including the integer seams. -/
theorem periodic_fields (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {q : Cyl} (hw : q.2∈ball 0 r) :
    let E := periodicPosition F H
    E q∈Ω ∧ ContDiffAt ℝ ∞ E q ∧ (ψ (E q)-ψ y,totalPressure p B (E q)-totalPressure p B y)=q.2 ∧
    fderiv ℝ E q (normComponents F H B q.2)=B (E q) ∧
    fderiv ℝ E q (normComponents F H (transverse B p) q.2)=transverse B p (E q) ∧
    act B (totalPressure p B) (E q)=sectionSpeed F B q.2 ∧ pairing B u (E q)=sectionPairing F B u q.2 ∧
    u (E q)=(H q.2.1)⁻¹ • fderiv ℝ E q et := by
  let R := fun w : ℝ×ℝ => H w.1
  let s := toIcoMod (p:=(1:ℝ)) zero_lt_one 0 q.1
  let E := periodicPosition F H
  have sr : ContDiffOn ℝ ∞ R (ball 0 r) := fun w hw => (ch.return_smoothAt hw).contDiffWithinAt
  have su x (hx : x∈Ω) := (smoothAt_of_near qs.smoothU (subset_closure hx)).of_le (by simp : (1:WithTop ℕ∞)≤∞)
  obtain ⟨_,smooth,germs,actual⟩ := QSR.FrontPeriodic.normalized_flow_extension ch.patch su ch.smooth sr ch.returns
  have rep : s∈Ico (0:ℝ) 1 := toIcoMod_mem_Ico' zero_lt_one q.1
  have inside : (s,q.2)∈Icc (0:ℝ) 1 ×ˢ ball 0 r := ⟨Ico_subset_Icc_self rep,hw⟩
  have derEq : fderiv ℝ E q=fderiv ℝ (normalized F H) (s,q.2) :=
    (wrapped_derivative (F:=normalized F H) q).trans ((germs _ inside).1.fderiv_eq (𝕜:=ℝ))
  have tm := ch.at_normalized_time inside
  have both := ch.normalized_fields dom eq qs hw tm (q:=(s,q.2))
  have base := ch.base_mem hw
  have pn := ch.patch.inside (s*H q.2.1,q.2) ⟨tm,hw⟩
  have vel := ch.normalized_push_of_no_shear (q:=(s,q.2)) hw tm et (by change fderiv ℝ _ _ 0=0; exact map_zero _)
  have one : ((et.1/H q.2.1,et.2):Cyl)=(H q.2.1)⁻¹ • et := by simp [et,one_div]
  rw [one,map_smul,show fderiv ℝ F (s*H q.2.1,q.2) et=u (E q) from ch.patch.velocity _ ⟨tm,hw⟩] at vel
  change E q∈Ω ∧ ContDiffAt ℝ ∞ E q ∧ _ ∧ fderiv ℝ E q _=_ ∧ fderiv ℝ E q _=_ ∧ _ ∧ _ ∧ _= _ • fderiv ℝ E q et
  rw [derEq]
  exact ⟨pn,smooth.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hw⟩),
    ch.labels (s*H q.2.1,q.2) ⟨tm,hw⟩,both.1,both.2,(total_along_field eq pn).trans
      (strongQS_generator_flow_observations dom eq qs ch.patch tm hw).2.1,
    strongQS_generator_flow_magnetic_dot_generator dom eq qs ch.patch hw tm,vel.symm⟩

/-- All-angle velocity and transverse coefficients with the ordering (absolute
flux, angle) required by the physical PDE on each fixed total-pressure slice. -/
theorem pressure_slice_coefficients (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {l : ℝ} {q : ℝ×ℝ} (hw : (q.1-ψ y,l)∈ball (0:ℝ×ℝ) r)
    (gn : sectionSpeed F B (q.1-ψ y,l)≠0) :
    let w := (q.1-ψ y,l)
    let x := pressureSlice F H (ψ y) l
    let g := sectionSpeed F B w
    let C := sectionPairing F B u w
    let a := angularCoefficient F H B p w
    x q∈Ω ∧ ContDiffAt ℝ ∞ x q ∧ ψ (x q)=q.1 ∧ totalPressure p B (x q)=totalPressure p B y+l ∧
    act B (totalPressure p B) (x q)=g ∧ pairing B u (x q)=C ∧
    u (x q)=(H w.1)⁻¹ • fderiv ℝ x q (0,1) ∧
    transverse B p (x q)=(-(C*g)) • fderiv ℝ x q (1,0)+(-(a*g)) • fderiv ℝ x q (0,1) := by
  let w := (q.1-ψ y,l)
  let E := periodicPosition F H
  let arg := fun b : ℝ×ℝ => (b.2,b.1-ψ y,l)
  let x := pressureSlice F H (ψ y) l
  have data := ch.periodic_fields dom eq qs (q:=(q.2,w)) hw
  change E (q.2,w)∈Ω ∧ ContDiffAt ℝ ∞ E (q.2,w) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at data
  have de := (data.2.1.differentiableAt (by simp)).hasFDerivAt
  have sa : ContDiff ℝ ∞ arg := contDiff_snd.prodMk ((contDiff_fst.sub contDiff_const).prodMk contDiff_const)
  have da := hasFDerivAt_snd (𝕜:=ℝ) (p:=q) |>.prodMk (((hasFDerivAt_fst (p:=q)).sub_const (ψ y)).prodMk (hasFDerivAt_const (𝕜:=ℝ) l q))
  have dc := de.comp q da
  have radial : fderiv ℝ x q (1,0)=fderiv ℝ E (q.2,w) ex := by
    change fderiv ℝ (E ∘ arg) q _=_
    rw [dc.fderiv]
    rfl
  have angular : fderiv ℝ x q (0,1)=fderiv ℝ E (q.2,w) et := by
    change fderiv ℝ (E ∘ arg) q _=_
    rw [dc.fderiv]
    rfl
  have raw := (ch.raw_components dom eq qs hw).2.1
  let v := normComponents F H (transverse B p) w
  let a := angularCoefficient F H B p w
  let C := sectionPairing F B u w
  let g := sectionSpeed F B w
  change v.2=(-C*g,0) at raw
  have alpha : -(a*g)=v.1 := by dsimp only [a,angularCoefficient,g,v]; rw [div_mul_cancel₀ _ gn,neg_neg]
  have idn : v=(-(C*g)) • ex+(-(a*g)) • et := by
    rw [alpha]; exact Prod.ext (by simp [et,ex]) (by simp [ex,et,raw,neg_mul])
  obtain ⟨ip,se,obs,_,dz,gs,ps,us⟩ := data
  have zn := dz.symm
  change transverse B p (x q)=fderiv ℝ E (q.2,w) v at zn
  rw [idn,map_add,map_smul,map_smul,←radial,←angular] at zn
  have f0 := congrArg Prod.fst obs
  have t0 := congrArg Prod.snd obs
  change ψ (x q)-ψ y=q.1-ψ y at f0
  change totalPressure p B (x q)-totalPressure p B y=l at t0
  exact ⟨ip,se.comp (f:=arg) q sa.contDiffAt,(by linarith : ψ (x q)=q.1),by linarith,gs,ps,angular ▸ us,zn⟩

#print axioms periodic_fields
#print axioms pressure_slice_coefficients
end ActualChart
end QSR.FrontCoordinates
