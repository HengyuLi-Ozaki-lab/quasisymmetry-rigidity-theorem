import QSR.Release2.front_coordinates.transverse_transport

/-! Actual normalized field coefficients on the previously constructed chart. -/
noncomputable section
namespace QSR.FrontCoordinates
open QSR.Target QSR.LocalJet QSR.FrontMark QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.TransverseFlux QSR.TokamakTaylor Matrix Set Filter Function Metric
open scoped Topology ContDiff
open private total_smooth from QSR.Release2.front_coupling.marked_tube

def normalized (F : Cyl→V) (H : ℝ→ℝ) (q : Cyl) : V := F (q.1*H q.2.1,q.2)

def normComponents (F : Cyl→V) (H : ℝ→ℝ) (Y : Field) (w : ℝ×ℝ) : Cyl :=
  ((pullBase F Y w).1/H w.1,(pullBase F Y w).2)

/-- All analytic premises below are precisely data supplied on the same chart by
the marked stopping theorem. The point and the functions are parameters, so any
other consumer can take exactly these witnesses. -/
structure ActualChart (Ω : Set V) (B u : Field) (p ψ : Scalar) (y : V) (J : Set ℝ)
    (r : ℝ) (H : ℝ→ℝ) (F : Cyl→V) : Prop where
  positive : 0<r
  patch : GeneratorFlowPatch Ω u J (ball 0 r) F
  smooth : ContDiffOn ℝ ∞ F (J ×ˢ ball 0 r)
  periodSmooth : ContDiffOn ℝ ∞ H (Ioo (-r) r)
  returns : ∀ w∈ball (0:ℝ×ℝ) r, 0<H w.1 ∧ H w.1∈J ∧ F (H w.1,w)=F (0,w)
  labels : ∀ q∈J ×ˢ ball 0 r, (ψ (F q)-ψ y,totalPressure p B (F q)-totalPressure p B y)=q.2
  nonsingular : ∀ q∈J ×ˢ ball 0 r, Bijective (fderiv ℝ F q)
  mark : ∀ t∈J, alongB B (F (t,0))≠0 ∧ fderiv ℝ (totalPressure p B) (F (t,0)) (grad ψ (F (t,0)))≠0
  pureCenter : B (F (0,0)) ⬝ᵥ u (F (0,0))=0
  injective : InjOn (normalized F H) (Ico 0 1 ×ˢ ball 0 r)
  seam : ∀ w∈ball (0:ℝ×ℝ) r, normalized F H (1,w)=normalized F H (0,w)

theorem actual_chart_exists {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {z : V} (iz : z∈Ω) (pos : 0 < |ψ z-α|)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ z-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    (nonconstant : ∃ y∈closure Ω, ψ y=ψ z ∧ strength B y≠strength B z)
    (pure : ∀ y∈closure Ω, ψ y=ψ z → B y ⬝ᵥ u y=0) :
    ∃ y∈Ω, ψ y=ψ z ∧ ∃ J r H F, ActualChart Ω B u p ψ y J r H F := by
  obtain ⟨y,iy,lv,J,r,H,F,rp,patch,sf,sh,ret,lab,mark,inj,seam,_⟩ :=
    pure_stopping_flow_chart dom eq qs ax axisValue iz pos covered nonconstant pure
  have m : ((0:ℝ),(0:ℝ×ℝ))∈J ×ˢ ball 0 r := ⟨patch.zeroMem,mem_ball_self rp⟩
  have l := congrArg Prod.fst (lab _ m).1
  change ψ (F (0,0))-ψ y=0 at l
  exact ⟨y,iy,lv,J,r,H,F,rp,patch,sf,sh,ret,fun q hq => (lab q hq).1,fun q hq => (lab q hq).2,
    mark,pure _ (subset_closure (patch.inside _ m)) ((sub_eq_zero.mp l).trans lv),inj,seam⟩

namespace ActualChart
variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ} {H : ℝ→ℝ} {F : Cyl→V}
variable (ch : ActualChart Ω B u p ψ y J r H F)
include ch

theorem base_mem {w : ℝ×ℝ} (hw : w∈ball 0 r) : ((0:ℝ),w)∈J ×ˢ ball 0 r := ⟨ch.patch.zeroMem,hw⟩

theorem return_smoothAt {w : ℝ×ℝ} (hw : w∈ball 0 r) : ContDiffAt ℝ ∞ (fun z : ℝ×ℝ => H z.1) w := by
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff] at hw
  have hl : w.1∈Ioo (-r) r := abs_lt.mp (by simpa only [Real.norm_eq_abs] using hw.1)
  exact (ch.periodSmooth.contDiffAt (isOpen_Ioo.mem_nhds hl)).comp w contDiffAt_fst

theorem at_normalized_time {q : Cyl} (hq : q∈Icc 0 1 ×ˢ ball 0 r) : q.1*H q.2.1∈J := by
  have p := ch.returns q.2 hq.2
  apply ch.patch.timeConvex.ordConnected.out ch.patch.zeroMem p.2.1
  exact ⟨mul_nonneg hq.1.1 p.1.le,(mul_le_mul_of_nonneg_right hq.1.2 p.1.le).trans (one_mul _).le⟩

private theorem label_differential (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {q : Cyl} (hq : q∈J ×ˢ ball 0 r) (v : Cyl) :
    (fderiv ℝ ψ (F q) (fderiv ℝ F q v),fderiv ℝ (totalPressure p B) (F q) (fderiv ℝ F q v))=v.2 := by
  let T := totalPressure p B
  have inside := ch.patch.inside q hq
  have df := ((ch.smooth.contDiffAt ((ch.patch.timeOpen.prod isOpen_ball).mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have dψ := (smoothAt_of_near qs.flux.smoothFlux (subset_closure inside)).differentiableAt (by simp)
  have dt := (total_smooth eq inside).differentiableAt (by simp)
  have de := ((dψ.hasFDerivAt.comp q df).sub_const (ψ y)).prodMk ((dt.hasFDerivAt.comp q df).sub_const (T y))
  have same : (fun x : Cyl => ((ψ ∘ F) x-ψ y,(T ∘ F) x-T y)) =ᶠ[𝓝 q] Prod.snd :=
    Filter.mem_of_superset ((ch.patch.timeOpen.prod isOpen_ball).mem_nhds hq) fun z hz => ch.labels z hz
  have grad := DFunLike.congr_fun (same.fderiv_eq (𝕜:=ℝ)) v
  rw [de.fderiv,fderiv_snd] at grad
  exact grad

theorem raw_components (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {w : ℝ×ℝ} (hw : w∈ball 0 r) :
    let x := F (0,w)
    (pullBase F B w).2=(0,alongB B x) ∧
    (pullBase F (transverse B p) w).2=(-(pairing B u x)*alongB B x,0) ∧
    ∀ t∈J, fderiv ℝ F (t,w) (pullBase F B w)=B (F (t,w)) ∧
      fderiv ℝ F (t,w) (pullBase F (transverse B p) w)=transverse B p (F (t,w)) := by
  have inv w hw := ch.nonsingular (0,w) (ch.base_mem hw)
  have m := ch.base_mem hw
  have inside := ch.patch.inside (0,w) m
  have b := (pullBase_data ch.patch ch.smooth (fun x hx => smoothAt_of_near eq.smoothB (subset_closure hx)) inv).2 w hw
  have z := (pullBase_data ch.patch ch.smooth (fun _ hx => transverse_smooth eq hx) inv).2 w hw
  have lb := (ch.label_differential eq qs m (pullBase F B w)).symm
  have lz := (ch.label_differential eq qs m (pullBase F (transverse B p) w)).symm
  rw [b] at lb
  rw [z] at lz
  have tangent : fderiv ℝ ψ (F (0,w)) (B (F (0,w)))=0 := (eval_grad ..).symm.trans (qs.flux.fieldTangent _ inside)
  have flux := transverse_flux dom eq qs inside
  change fderiv ℝ ψ (F (0,w)) (transverse B p (F (0,w)))=-(pairing B u (F (0,w)))*fderiv ℝ (totalPressure p B) (F (0,w)) (B (F (0,w))) at flux
  have bend : fderiv ℝ (totalPressure p B) (F (0,w)) (transverse B p (F (0,w)))=0 := by
    rw [←eval_grad,dotProduct_comm]; exact dot_cross_self .. 
  rw [tangent,total_along_field eq inside] at lb
  rw [flux,total_along_field eq inside,bend] at lz
  exact ⟨lb,lz,fun t ht => ⟨strongQS_generator_pushes_magnetic_field dom eq qs ch.patch hw ht b,
    generator_pushes_transverse dom eq qs ch.patch hw ht z⟩⟩

theorem clock_shear (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {w : ℝ×ℝ} (hw : w∈ball 0 r) :
    let R := fun z : ℝ×ℝ => H z.1
    fderiv ℝ R w (pullBase F B w).2=0 ∧ fderiv ℝ R w (pullBase F (transverse B p) w).2=0 := by
  let R := fun z : ℝ×ℝ => H z.1
  let x := F (0,w)
  have raw := ch.raw_components dom eq qs hw
  have sr : ContDiffOn ℝ ∞ R (ball 0 r) := fun z hz => (ch.return_smoothAt hz).contDiffWithinAt
  have ret z (hz : z∈ball 0 r) := (ch.returns z hz).2
  have C := (return_derivative_constraints dom eq qs ch.patch sr ret ch.labels ch.nonsingular hw).2 ((1,0):ℝ×ℝ)
  have g := raw.1
  have z := raw.2.1
  change (pullBase F B w).2=(0,alongB B x) at g
  change (pullBase F (transverse B p) w).2=(-(pairing B u x)*alongB B x,0) at z
  have dH : DifferentiableAt ℝ H w.1 := by
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff] at hw
    exact (ch.periodSmooth.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp (by simpa only [Real.norm_eq_abs] using hw.1)))).differentiableAt (by simp)
  constructor
  · rw [g,show fderiv ℝ R w=(fderiv ℝ H w.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) from
      (dH.hasFDerivAt.comp w hasFDerivAt_fst).fderiv,ContinuousLinearMap.comp_apply]
    exact map_zero _
  · have scl : ((-(pairing B u x)*alongB B x,0):ℝ×ℝ)=(-(pairing B u x)*alongB B x) • (1,0) := by simp
    change pairing B u x*fderiv ℝ R w (1,0)=0 at C
    change fderiv ℝ R w (pullBase F (transverse B p) w).2=0
    rw [z,scl,map_smul,smul_eq_mul]
    linear_combination -(alongB B x)*C

theorem normalized_push_of_no_shear {q : Cyl} (hw : q.2∈ball 0 r) (ht : q.1*H q.2.1∈J) (k : Cyl)
    (shear : fderiv ℝ (fun w : ℝ×ℝ => H w.1) q.2 k.2=0) :
    fderiv ℝ (normalized F H) q (k.1/H q.2.1,k.2)=fderiv ℝ F (q.1*H q.2.1,q.2) k := by
  let R := fun z : ℝ×ℝ => H z.1
  have dR := ((ch.return_smoothAt hw).differentiableAt (by simp)).hasFDerivAt
  have dh := dR.comp q (hasFDerivAt_snd (p:=q))
  have ds := (hasFDerivAt_fst (p:=q)).mul dh
  have m : (q.1*H q.2.1,q.2)∈J ×ˢ ball 0 r := ⟨ht,hw⟩
  have df := ((ch.smooth.contDiffAt ((ch.patch.timeOpen.prod isOpen_ball).mem_nhds m)).differentiableAt (by simp)).hasFDerivAt
  have changeTime := df.comp q (ds.prodMk hasFDerivAt_snd)
  change fderiv ℝ (F ∘ fun z : Cyl => (z.1*(R ∘ Prod.snd) z,z.2)) q _=_
  rw [changeTime.fderiv,ContinuousLinearMap.comp_apply]
  apply congrArg (fderiv ℝ F _)
  apply Prod.ext
  · change q.1*fderiv ℝ R q.2 k.2+(H q.2.1)*(k.1/H q.2.1)=k.1
    rw [shear,mul_zero,zero_add,mul_comm (H q.2.1),div_mul_cancel₀ _ (ch.returns q.2 hw).1.ne']
  · rfl

/-- On the true normalized patch the two pushed fields have smooth label-only
components. They are valid on every angle mapped into the original time set. -/
theorem normalized_fields (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {q : Cyl} (hw : q.2∈ball 0 r) (ht : q.1*H q.2.1∈J) :
    fderiv ℝ (normalized F H) q (normComponents F H B q.2)=B (normalized F H q) ∧
    fderiv ℝ (normalized F H) q (normComponents F H (transverse B p) q.2)=
      transverse B p (normalized F H q) := by
  have raw := ch.raw_components dom eq qs hw
  have shear := ch.clock_shear dom eq qs hw
  exact ⟨(ch.normalized_push_of_no_shear hw ht _ shear.1).trans (raw.2.2 _ ht).1,
    (ch.normalized_push_of_no_shear hw ht _ shear.2).trans (raw.2.2 _ ht).2⟩

#print axioms clock_shear
#print axioms normalized_push_of_no_shear
#print axioms raw_components
#print axioms normalized_fields
end ActualChart
#print axioms actual_chart_exists
end QSR.FrontCoordinates
