import QSR.Release2.a3_turn.normal_division_taylor
import QSR.Release2.a3_turn.normal_division_collar
import QSR.RegularProfile

noncomputable section
namespace QSR.FrontCramer.NormalDivision
open QSR.LocalJet QSR.Target QSR.FluxTransport QSR.GradedFront QSR.TokamakMeridionalObstruction
open QSR.RotationVariation QSR.FrontCramer.Turn Set Filter MeasureTheory
open scoped Topology ContDiff
open private normalJet_smooth from QSR.Release2.a3.inner_band_jets

/-- All physical lower transverse jets are read on the original complete
level. The displayed integral defines a single ambient quotient on one open
neighborhood, with a factorial-normalized trace even at zero flux offset. -/
theorem normal_strength_division {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {y : V} (iy : y∈Ω) (ry : grad ψ y≠0) (n : ℕ)
    (lower : ∀ k<n+1,constant Ω ψ (normalJet ψ (strength B) k) y) :
    ∃ (O : Set V) (H : ℝ→ℝ) (f : Scalar),IsOpen O ∧ level Ω ψ y⊆O ∧ O⊆Ω ∧
      (∀ᶠ s in 𝓝 (0:ℝ),ContDiffAt ℝ ∞ H s) ∧
      (∀ x∈O,ContDiffAt ℝ ∞ f x) ∧
      (∀ x∈O,totalPressure p B x=H (offset ψ (ψ y) x)+(offset ψ (ψ y) x)^(n+1)*f x) ∧
      ∀ x∈level Ω ψ y,((n+1).factorial:ℝ)*f x=normalJet ψ (strength B) (n+1) x := by
  obtain ⟨c⟩ := original_collar dom he qs iy ry
  let h := strength B
  let Q := normalJet ψ h
  let s := offset ψ (ψ y)
  let J (x : V) (k : ℕ) (t : ℝ) := Q k (c.map (x,t))
  let f (x : V) := ∫ t in (0:ℝ)..1,(1-t)^n/(n.factorial:ℝ)*J x (n+1) t
  let poly (v : ℝ) := ∑ k∈Finset.range (n+1),v^k/(k.factorial:ℝ)*Q k y
  have sub : c.O⊆Ω := fun x hx => (c.finish x hx) ▸ (c.regular x hx 1 right_mem_uIcc).1
  have smoothQ (x : V) (hx : x∈c.O) (k : ℕ) (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      ContDiffAt ℝ ∞ (Q k) (c.map (x,t)) :=
    normalJet_smooth he qs.flux (subset_closure (c.regular x hx t ht).1) (c.regular x hx t ht).2 k
  have sf (x : V) (hx : x∈c.O) : ContDiffAt ℝ ∞ f x := by
    apply tokamak_fixed_interval_integral_smooth (a:=(0:ℝ)) (b:=1) (D:=c.O)
      (F:=fun q : V×ℝ => (1-q.2)^n/(n.factorial:ℝ)*Q (n+1) (c.map q)) c.openO _ hx
    intro z hz t ht
    exact (((contDiffAt_const.sub contDiffAt_snd).pow n).div_const _).mul
      ((smoothQ z hz (n+1) t ht).comp (z,t) c.smooth.contDiffAt)
  have jets (x : V) (hx : x∈c.O) (k : ℕ) (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) :
      HasDerivAt (J x k) (s x*J x (k+1) t) t := by
    have chain := ((smoothQ x hx k t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (c.velocity x hx t ht)
    simpa only [J,s,Q,normalJet,map_smul,smul_eq_mul] using chain
  have strengthEq (x : V) (hx : x∈c.O) : h x=poly (s x)+(s x)^(n+1)*f x := by
    have taylor := physical_taylor (J x) (s x) n (jets x hx)
    have at0 (k : ℕ) (hk : k∈Finset.range (n+1)) : J x k 0=Q k y :=
      lower k (Finset.mem_range.mp hk) _ (c.start x hx)
    have sum : (∑ k∈Finset.range (n+1),(s x)^k/(k.factorial:ℝ)*J x k 0)=poly (s x) :=
      Finset.sum_congr rfl (fun k hk => by rw [at0 k hk])
    rw [sum] at taylor
    simpa only [J,Q,normalJet,c.finish x hx] using taylor
  have trace (x : V) (hx : x∈level Ω ψ y) : ((n+1).factorial:ℝ)*f x=Q (n+1) x := by
    simpa only [f,J,c.fixed x hx] using kernel_at_center n (Q (n+1) x)
  obtain ⟨P,pp⟩ := qs.flux.pressureProfile
  let H (v : ℝ) := 2*P (ψ y+v)+poly v
  obtain ⟨l,r,center,sp⟩ := regular_pressure_profile_interval dom he qs.flux iy pp
    (fun nz => ry (funext fun i => by simp [grad,nz]))
  have sPoly : ContDiff ℝ ∞ poly := ContDiff.sum (s:=Finset.range (n+1)) (fun k _ =>
    ((contDiff_id.pow k).div_const _).mul contDiff_const)
  have localH : ∀ᶠ t in 𝓝 (0:ℝ),ContDiffAt ℝ ∞ H t := by
    have c0 : Continuous (fun v : ℝ => ψ y+v) := continuous_const.add continuous_id
    have nh : ∀ᶠ v in 𝓝 (0:ℝ),ψ y+v∈Ioo l r :=
      (c0.continuousAt (x:=0)).eventually (isOpen_Ioo.mem_nhds (by simpa using center))
    filter_upwards [nh] with v hv
    exact (contDiffAt_const.mul (((sp _ hv).contDiffAt (isOpen_Ioo.mem_nhds hv)).comp v
      (contDiffAt_const.add contDiffAt_id))).add sPoly.contDiffAt
  refine ⟨c.O,H,f,c.openO,c.cover,sub,localH,sf,?_,trace⟩
  intro x hx
  change 2*p x+h x=2*P (ψ y+s x)+poly (s x)+(s x)^(n+1)*f x
  rw [pp x (subset_closure (sub hx)),strengthEq x hx,show ψ y+s x=ψ x from by dsimp [s,offset];ring]
  ring

/-- Direct consumer of the original graded finite-H definition. Uniform
open-set division is performed first, then converted to bilateral ambient germs.
The same scalar f is nonconstant on the original level. -/
theorem finiteH_representation {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (he : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {y : V} (iy : y∈Ω) (ry : grad ψ y≠0) (finite : finiteH Ω B ψ y) :
    ∃ (n : ℕ) (H : ℝ→ℝ) (f : Scalar),(∀ᶠ s in 𝓝 (0:ℝ),ContDiffAt ℝ ∞ H s) ∧
      (∀ x∈level Ω ψ y,(∀ᶠ z in 𝓝 x,ContDiffAt ℝ ∞ f z) ∧
        totalPressure p B =ᶠ[𝓝 x] fun z => H (offset ψ (ψ y) z)+(offset ψ (ψ y) z)^(n+1)*f z) ∧
      ∃ x∈level Ω ψ y,∃ w∈level Ω ψ y,f x≠f w := by
  obtain ⟨j,pos,low,fail⟩ := finite
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨O,H,f,op,so,_,localH,sf,present,trace⟩ := normal_strength_division dom he qs iy ry n low
  refine ⟨n,H,f,localH,fun x hx => ⟨Filter.mem_of_superset (op.mem_nhds (so hx)) (fun z hz => sf z hz),
    Filter.mem_of_superset (op.mem_nhds (so hx)) (fun z hz => present z hz)⟩,?_⟩
  have sy : y∈level Ω ψ y := ⟨subset_closure iy,rfl⟩
  by_contra no
  apply fail
  intro x hx
  rw [←trace x hx,←trace y sy]
  exact congrArg (fun a : ℝ => ((n+1).factorial:ℝ)*a) (by_contra fun h => no ⟨x,hx,y,sy,h⟩)

#print axioms normal_strength_division
#print axioms finiteH_representation
end QSR.FrontCramer.NormalDivision
