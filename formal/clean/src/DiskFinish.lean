import DiskShift

/-! Apply the phase solver to the actual pulled-back magnetic one-form. -/
noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open QSR.Current Set Filter Matrix
open scoped ContDiff Topology
open private exterior from Physical

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {F G : Z → V}
  {c q K lam ε : ℝ} {m : Mark Ω B Ψ} {R : Plane → V} {D : Set Plane}

namespace Plate

structure Unphased (m : Mark Ω B Ψ) (u : Target.Field) (c q : ℝ) (R : Plane → V) : Prop where
  sm : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ R w
  orig : R 0 = m.x
  xCol : colAt R (1,0) 0 = label B m.x 1 0
  yCol : colAt R (0,1) 0 = label B m.x 0 1
  labels : ∀ᶠ z : Plane in 𝓝 0, (Ψ (R z) - Ψ m.x)/(c*q^2) = quad m.a m.b z
  mx : coeff (mass u c q R) 1 0 = -1
  my : coeff (mass u c q R) 1 1 = 0

theorem dform {z : Plane} (he : Equilibrium Ω B p) (q : ℝ) (ins : R z ∈ Ω)
    (sm : ContDiffAt ℝ ∞ R z) (d e : Plane) :
    partialD d (form B q R e) z =
    (B (R z) ⬝ᵥ fderiv ℝ (fderiv ℝ R) z d e +
      fderiv ℝ B (R z) (colAt R d z) ⬝ᵥ colAt R e z) / q := by
  have df := sm.differentiableAt (by simp)
  have db := (smoothAt_of_near he.smoothB (subset_closure ins)).differentiableAt (by simp)
  have dd := (sm.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have dh := (ContinuousLinearMap.apply ℝ V e).hasFDerivAt.comp z dd.hasFDerivAt
  have both := (dotCLM.hasFDerivAt_of_bilinear (db.hasFDerivAt.comp z df.hasFDerivAt) dh).mul_const' q⁻¹
  unfold form
  simp only [div_eq_mul_inv]
  exact DFunLike.congr_fun both.fderiv d

theorem exterior_form {z : Plane} (he : Equilibrium Ω B p) (q : ℝ) (ins : R z ∈ Ω)
    (sm : ContDiffAt ℝ ∞ R z) :
    Phase.rot (form B q R (1,0)) (form B q R (0,1)) z = minor (current B) q R z := by
  have ss := sm.of_le (m:=2) (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  change partialD (1,0) (form B q R (0,1)) z +
    (-1)*partialD (0,1) (form B q R (1,0)) z = _
  rw [neg_one_mul,←sub_eq_add_neg,dform he q ins sm,dform he q ins sm,
    ss.isSymmSndFDerivAt (by norm_num) (1,0) (0,1), ←sub_div,add_sub_add_left_eq_sub,
    ← eval_fieldJet,← eval_fieldJet,exterior]
  simp only [minor,area,smul_dotProduct,smul_eq_mul,inv_mul_eq_div]
  rfl

theorem gauge_of_forms (he : Equilibrium Ω B p)
    (sm : ∀ᶠ w in 𝓝 (0:Plane), ContDiffAt ℝ ∞ R w)
    (inside : ∀ᶠ w in 𝓝 (0:Plane), R w ∈ Ω)
    {a b : Phase.Scalar} (ha : form B q R (1,0) =ᶠ[𝓝 0] a)
    (hb : form B q R (0,1) =ᶠ[𝓝 0] b)
    (data : Agree 4 (coeff (Phase.radial a b))
      (Moving.radialCurl K (coeff (Phase.rot a b)))) : gauge B q K R := by
  have x : radial B q R =ᶠ[𝓝 0] Phase.radial a b := by
    filter_upwards [ha,hb] with z az bz
    change z.1 * form B q R (1,0) z + z.2 * form B q R (0,1) z = _
    rw [az,bz]
    rfl
  have y : minor (current B) q R =ᶠ[𝓝 0] Phase.rot a b := by
    filter_upwards [sm,inside,D_congr ha (0,1),D_congr hb (1,0)] with z sz iz da db
    rw [← exterior_form he q iz sz]
    simp only [Phase.rot,Phase.scaleF,Pi.add_apply,da,db]
  unfold gauge
  rw [Taylor.congr x,Taylor.congr y]
  exact data

def pair0 (B u : Target.Field) (c q : ℝ) (R : Plane → V) (z : Plane) :=
  (u (R z) ⬝ᵥ B (R z))/(c*q^2)

theorem pair_deriv (hq : StrongQS Ω B p Ψ u) (he : Equilibrium Ω B p)
    (ax : Physical.Axis Ω B u p Ψ c q K lam ε)
    (sm : ContDiffAt ℝ ∞ R 0) (hx : R 0 ∈ Ω) (hz : grad Ψ (R 0) = 0) (d : Plane) :
    partialD d (pair0 B u c q R) 0 = 0 := by
  obtain ⟨_,uc,j,_⟩ := ax.data _ (subset_closure hx) hz
  have cov : grad (fun z => u z ⬝ᵥ B z) (R 0) = 0 := by
    have e := hq.covectorEq _ hx
    change current B (R 0) ×₃ u (R 0) + _ = 0 at e
    simpa only [j,uc,LinearMap.map_smul₂,map_smul,LinearMap.smul_apply,cross_self,smul_zero,
      zero_add] using e
  let H := fun z => u z ⬝ᵥ B z
  have db := (smoothAt_of_near he.smoothB (subset_closure hx)).differentiableAt (by simp)
  have du := (smoothAt_of_near hq.smoothU (subset_closure hx)).differentiableAt (by simp)
  have dh : DifferentiableAt ℝ H (R 0) :=
    (dotCLM.hasFDerivAt_of_bilinear du.hasFDerivAt db.hasFDerivAt).differentiableAt
  have h := (dh.hasFDerivAt.comp 0 (sm.differentiableAt (by simp)).hasFDerivAt).mul_const' (c*q^2)⁻¹
  have eq : pair0 B u c q R = fun z => (H ∘ R) z * (c*q^2)⁻¹ := by
    funext z
    exact div_eq_mul_inv _ _
  rw [partialD,eq,h.fderiv]
  change fderiv ℝ H (R 0) (fderiv ℝ R 0 d) * (c*q^2)⁻¹ = 0
  rw [← eval_grad,show grad H (R 0)=0 from cov,dotProduct_zero,zero_mul]

theorem beta_pair {z : Plane} (hz : At Ω u c q F (0,z)) :
    beta B q F S (0,z) = pair0 B u c q (fun w => F (0,w)) z := by
  unfold beta pair0
  rw [hz.velocity,dotProduct_smul,dotProduct_comm,smul_eq_mul]
  field_simp [hz.ratio,hz.speed.ne']
  ring_nf
  simp


theorem phase (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (ax : Physical.Axis Ω B u p Ψ c q K lam ε)
    (base : Unphased m u c q R) :
    let a := form B q R (1,0)
    let b := form B q R (0,1)
    let C := pair0 B u c q R
    ∃ f : Plane → ℝ, smooth f ∧ Agree 1 (coeff f) 0 ∧
      Agree 4 (coeff (Phase.radial (Phase.xnew a C f) (Phase.ynew b C f)))
        (Moving.radialCurl K (coeff (Phase.rot (Phase.xnew a C f) (Phase.ynew b C f)))) := by
  have reg := m.arc.points 0 m.arc.origin
  rw [m.arc.mark] at reg
  have hx : R 0 ∈ Ω := base.orig.symm ▸ reg.1
  have hz : grad Ψ (R 0) = 0 := base.orig.symm ▸ reg.2.1
  have ins : ∀ᶠ z in 𝓝 (0:Plane), R z ∈ Ω :=
    base.sm.self_of_nhds.continuousAt (ho.isOpen.mem_nhds hx)
  have bs : ∀ᶠ z in 𝓝 (0:Plane), ContDiffAt ℝ ∞ (B ∘ R) z := by
    filter_upwards [base.sm,ins] with z sz iz using
      (smoothAt_of_near he.smoothB (subset_closure iz)).comp z sz
  have sf (d : Plane) : smooth (form B q R d) := by
    filter_upwards [base.sm,bs] with z sz bz using
      ((dotCLM.contDiff.contDiffAt.comp z bz).clm_apply
        ((sz.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=d)))).div_const _
  have sc : smooth (pair0 B u c q R) := by
    filter_upwards [base.sm,bs,ins] with z sz bz iz
    have su := (smoothAt_of_near hq.smoothU (subset_closure iz)).comp z sz
    exact ((dotCLM.contDiff.contDiffAt.comp z su).clm_apply bz).div_const _
  have bg : B m.x ⬝ᵥ grad (strength B) m.x = 0 :=
    (eval_grad _ _ _).trans (QSR.GermFlux.axis_observations ho he hq reg.1 reg.2.1).1
  have col0 (l n : ℝ) : B m.x ⬝ᵥ label B m.x l n = 0 := by
    simp only [label,dotProduct_smul,dotProduct_add,dot_self_cross,bg,smul_zero,add_zero]
  have nz : pair0 B u c q R 0 ≠ 0 := by
    obtain ⟨sq,uc,_⟩ := ax.data _ (subset_closure hx) hz
    unfold pair0
    rw [uc,smul_dotProduct,smul_eq_mul,show B (R 0) ⬝ᵥ B (R 0) = q^2 from sq]
    exact div_ne_zero (mul_ne_zero ax.ratio (pow_ne_zero 2 ax.speed.ne'))
      (mul_ne_zero ax.ratio (pow_ne_zero 2 ax.speed.ne'))
  apply Phase.normalize K (sf _) (sf _) sc _ _ nz
    (pair_deriv hq he ax base.sm.self_of_nhds hx hz _)
    (pair_deriv hq he ax base.sm.self_of_nhds hx hz _)
  · rw [form,base.xCol,base.orig,col0,zero_div]
  · rw [form,base.yCol,base.orig,col0,zero_div]

theorem realize (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (ax : Physical.Axis Ω B u p Ψ c q K lam ε)
    (base : Unphased m u c q R) :
    ∃ T : Plane → V, Shape m u c q K T := by
  obtain ⟨f,sf,vf,solve⟩ := phase ho he hq ax base
  have f0 : f 0 = 0 := (Taylor.origin f).symm.trans (vf 0 (by decide) 0)
  have fx : partialD (1,0) f 0 = 0 := (first f).1.symm.trans (vf 1 le_rfl 0)
  have fy : partialD (0,1) f 0 = 0 := (first f).2.symm.trans (vf 1 le_rfl 1)
  have reg := m.arc.points 0 m.arc.origin
  rw [m.arc.mark] at reg
  obtain ⟨G,D,patch,orig,sm,h⟩ := Moving.from_plate ho he hq (subset_closure reg.1)
    reg.2.1 R base.sm base.orig
  let F := G ∘ clock c q
  let T := shifted F f
  have near : ∀ᶠ z in 𝓝 (0:Plane), z ∈ D := patch.labelsOpen.mem_nhds orig
  have fst : (fun z => F (0,z)) =ᶠ[𝓝 0] R := by
    simpa only [F,Function.comp_apply,clock_apply,mul_zero] using h
  have atz : ∀ᶠ z : Plane in 𝓝 0, At Ω u c q F (0,z) :=
    near.mono fun z hz => clock_at patch ax.ratio ax.speed (z:=(0,z)) ⟨mem_univ _,hz⟩
  have aft : ∀ᶠ z : Plane in 𝓝 0, At Ω u c q F (f z,z) :=
    near.mono fun z hz => clock_at patch ax.ratio ax.speed (z:=(f z,z)) ⟨mem_univ _,hz⟩
  have st : ∀ᶠ z in 𝓝 (0:Plane), ContDiffAt ℝ ∞ T z := by
    filter_upwards [sf,near] with z sz hz
    have mem : clock c q (f z,z) ∈ ((univ : Set ℝ) ×ˢ D) := ⟨mem_univ _,hz⟩
    have zz : ContDiffAt ℝ ∞ F (f z,z) :=
      (sm.contDiffAt ((isOpen_univ.prod patch.labelsOpen).mem_nhds mem)).comp (f z,z)
        (clock c q).contDiff.contDiffAt
    exact zz.comp (f:=fun w => (f w,w)) z (sz.prodMk contDiffAt_id)
  have col (d : Plane) (zero : partialD d f 0 = 0) : colAt T d 0 = colAt R d 0 := by
    have val := shift_column (sf.self_of_nhds.differentiableAt (by simp)) aft.self_of_nhds d
    rw [zero,zero_smul,add_zero,f0] at val
    exact val.trans (columns fst atz d).self_of_nhds
  have laws := shift_laws patch orig ho he hq ax.ratio ax.speed sf
  have massEq : coeff (mass u c q T) = coeff (mass u c q R) :=
    (Taylor.congr (f:=mass u c q T) (g:=fun z => M F (0,z))
      (laws.mono fun _ hz => hz.2.1)).trans (transport he fst atz).1
  have pull (d : Plane) :
      form B q T d =ᶠ[𝓝 0] form B q R d + pair0 B u c q R * partialD d f := by
    filter_upwards [laws,fst,atz,columns fst atz d] with z wz ez az cz
    change F (0,z) = R z at ez
    have v : beta B q F (0,d) (0,z) = form B q R d z := by
      rw [beta,ez,cz]; rfl
    have u0 : beta B q F S (0,z) = pair0 B u c q R z := by
      rw [beta_pair az]
      simp only [pair0,ez]
    exact (wz.2.2 d).trans (congrArg₂ (· + ·) v (congrArg (fun t => t * partialD d f z) u0))
  refine ⟨T,st,?_,(col _ fx).trans base.xCol,(col _ fy).trans base.yCol,?_,?_,?_,?_⟩
  · change F (f 0,0) = m.x
    rw [f0]
    exact fst.self_of_nhds.trans base.orig
  · filter_upwards [laws,fst,base.labels] with z wz ez lab
    have y : Ψ (T z) = Ψ (F (0,z)) := wz.1
    rw [y,ez]
    exact lab
  · rw [massEq,base.mx]
  · rw [massEq,base.my]
  · exact gauge_of_forms he st (aft.mono fun _ h => h.inside) (pull _) (pull _) solve

end Plate

def MorseLift : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ c q K lam ε, Physical.Axis Ω B u p Ψ c q K lam ε →
    (∃ m : Mark Ω B Ψ, Ready u m) →
    ∃ (m : Mark Ω B Ψ) (R : Plane → V), Ready u m ∧ Plate.Unphased m u c q R

theorem localLift_of_morse (mor : MorseLift) : LocalLift := by
  intro Ω B p Ψ u ho he hq c q K lam ε ax hit
  obtain ⟨m,R,ready,sh⟩ := mor Ω B p Ψ u ho he hq c q K lam ε ax hit
  obtain ⟨T,shape⟩ := Plate.realize ho he hq ax sh
  exact ⟨m,T,ready,shape⟩

theorem diskLift_of_morse (mor : MorseLift) : DiskLift :=
  diskLift_of_local (localLift_of_morse mor)

end QSR.Integration
