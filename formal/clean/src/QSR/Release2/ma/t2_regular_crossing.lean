import QSR.Release2.ma.nondegenerate_input
import QSR.Release2.ma.t2_interface_cutoff
import QSR.Release2.ma.t2_interface_vanishing
import QSR.Release2.ma.t2_interface_system
import QSR.Release2.ma.t2_interface_ball

/-! M-a. A true transverse regular point on a one-sided flux front has
a full neighbourhood on which the two original symmetry identities hold. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.TokamakInterfaceWeight QSR.TokamakInterfaceTransportJet QSR.TokamakInterfaceBall
open QSR.TokamakRellich Set Matrix Filter
open scoped Topology ContDiff

/-- Full two-sided physical continuation at any transverse regular point
with all strict inner flux levels known. The nondegeneracy test uses the
strength and generator of the given input. -/
theorem strongQS_transverse_regular_crossing {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (a c : V) {z : V} {α : ℝ} (inside : z∈Ω) (regular : grad ψ z≠0)
    (offAxis : 0 < |ψ z-α|)
    (lowerSide : ∀ y∈closure Ω, |ψ y-α| < |ψ z-α| →
      {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∈𝓝 y)
    (trans : (B z ⬝ᵥ u z)*alongB B z≠0) :
    {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∈𝓝 z := by
  classical
  let G := {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}
  let Z : Field := fun y => B y ×₃ grad (totalPressure p B) y
  let f := fun (i : Fin 3) y => corrected (K a c) B p y i
  let v := fun j => fluxJet j (act (K a c) ψ)
  have nonzero : tokamakGeneratorDot B u z*act B (totalPressure p B) z≠0 := by
    rw [field_total_pressure_action equ inside]
    change (u z ⬝ᵥ B z)*alongB B z≠0
    rw [dotProduct_comm (u z) (B z)]
    exact trans
  obtain ⟨O,H,op,mem,od,hH,sZ,sf,sv,reg,sys⟩ := physical_regular_system dom equ qs inside regular a c
  obtain ⟨offset,_,R,small,ball⟩ := physical_transverse_flux_ball (G:=G) dom equ qs inside regular offAxis lowerSide nonzero
    (by norm_num : (0:ℝ)<1)
  let o := z-offset • grad (fun y => (ψ y-α)^2) z
  have center : z∈annulus o R := ⟨ball.cutoff.self_of_nhds.2.1,ball.cutoff.self_of_nhds.2.2.1⟩
  have zSmooth : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ Z x := by
    filter_upwards [op.mem_nhds mem] with x hx
    exact (sZ x hx).contDiffAt (op.mem_nhds hx)
  obtain ⟨W,k,t,ow,zw,ann,kp,_,carleman⟩ := common_weight_patch ball.positive small center zSmooth ball.transverse
  obtain ⟨ρ,_,gap,compact,smooth,one,sub,_,high,_⟩ :=
    ball.cutoff_in_patch (P:=O∩W) ((op.inter ow).mem_nhds ⟨mem,zw⟩) (fun y h => lowerSide y (subset_closure h))
  let χ := tokamakRadialCutoff z ρ
  let b := interfacePhase o R z-ρ^2/(8*R^2)
  have inO : tsupport χ⊆O := sub.trans inter_subset_left
  have inW : tsupport χ⊆W := sub.trans inter_subset_right
  have zcont (x : V) (hx : x∈O) : ContinuousAt Z x := ((sZ x hx).contDiffAt (op.mem_nhds hx)).continuousAt
  obtain ⟨e,remainder⟩ := cutoff_system (Z:=Z) (f:=f) (v:=v) op
    (fun i x hx => (sf i x hx).contDiffAt (op.mem_nhds hx)) (fun i x hx => (sv i x hx).contDiffAt (op.mem_nhds hx))
    zcont (fun x hx => (sys x hx).1) (fun x hx => (sys x hx).2) smooth compact inO
  have low (x : V) (nz : e x≠0) : interfacePhase o R x≤b := by
    by_contra! above
    have hx := remainder.support (subset_tsupport _ nz)
    rcases high x hx above with plateau|known
    · exact nz (remainder.plateau x (inO hx) plateau).self_of_nhds
    · have germ := (physical_zero_germ_iff dom equ qs (od (inO hx)) (reg x (inO hx)) a c).mp known
      exact nz (remainder.known x (fun i => germ.mono fun _ h => h.1 i)
        (fun i => germ.mono fun _ h => h.2 i)).self_of_nhds
  obtain ⟨N₀,large⟩ := exists_nat_gt t
  have estimates : ∀ᶠ N : ℕ in atTop, Bounds o R ((N:ℝ)+1/4) k Z (cut χ f) (cut χ v) := by
    filter_upwards [eventually_ge_atTop (max 3 N₀)] with N hn
    have N3 : 3≤N := (le_max_left _ _).trans hn
    have Nt : (N₀:ℝ)≤N := by exact_mod_cast (le_max_right 3 N₀).trans hn
    have bound := carleman N N3 (show t≤(N:ℝ)+1/4 by linarith only [Nt,large])
    constructor
    · intro i
      obtain ⟨s,c',inc⟩ := remainder.field i
      exact (bound _ s c' (inc.trans inW)).1
    · intro j
      obtain ⟨s,c',inc⟩ := remainder.transport j
      exact (bound _ s c' (inc.trans inW)).2
  have am := inW.trans ann
  have allZero := high_phase_zero_germ ball.positive kp hH center gap
    (fun i => (remainder.field i).1) (fun i => (remainder.field i).2.1)
    (fun i => (remainder.field i).2.2.trans am)
    (fun i => (remainder.transport i).1) (fun i => (remainder.transport i).2.1)
    (fun i => (remainder.transport i).2.2.trans am)
    (fun i x hx => zcont x (inO ((remainder.transport i).2.2 hx)))
    remainder.continuous remainder.compact (remainder.support.trans am) remainder.nonneg low estimates remainder.lap remainder.tr
  apply (physical_zero_germ_iff dom equ qs inside regular a c).mpr
  filter_upwards [one,allZero] with x plateau both
  have hx : tokamakRadialCutoff z ρ x=1 := plateau
  exact ⟨fun i => by simpa only [cut,hx,one_mul] using both.1 i,
    fun j => by simpa only [cut,hx,one_mul] using both.2 j⟩

/-- If closed-domain invariance fails, every transverse point on the whole
first stopping level has a two-sided zero neighbourhood. In particular the
point at which the zero germ fails must itself have zero product. -/
theorem strongQS_smooth_circular_first_front_transverse_germs {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a c : V} {R₂ : ℝ} (axis : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-c)=0 ∧ (y-c) ⬝ᵥ (y-c)=R₂)
    (fail : ∃ y∈closure Ω, variation (K a c) B y≠0 ∨ act (K a c) ψ y≠0) :
    let G := {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}
    ∃ (α : ℝ) (w : V), let S := {x∈closure Ω | ψ x=ψ w}
      w∈S ∧ G∉𝓝 w ∧ IsCompact S ∧ S⊆Ω ∧ (∀ x∈S, grad ψ x≠0) ∧ 0 < |ψ w-α| ∧
      (∀ x∈closure Ω, |ψ x-α| < |ψ w-α| → G∈𝓝 x) ∧
      (∀ z∈S, (B z ⬝ᵥ u z)*alongB B z≠0 → G∈𝓝 z) ∧ (B w ⬝ᵥ u w)*alongB B w=0 := by
  intro G
  obtain ⟨α,w,mark,stop,compact,inner,reg,distance,lower,_⟩ :=
    strongQS_smooth_circular_stopping_surface dom equ qs axis rp circle fail
  have pass (z : V) (hz : z∈closure Ω ∧ ψ z=ψ w) (check : (B z ⬝ᵥ u z)*alongB B z≠0) :
      G∈𝓝 z := by
    apply strongQS_transverse_regular_crossing dom equ qs a c (α:=α) (inner hz) (reg z hz) _ _ check
    · simpa only [hz.2] using distance
    · simpa only [hz.2] using lower
  exact ⟨α,w,mark,stop,compact,inner,reg,distance,lower,pass,not_not.mp fun nz => stop (pass w mark nz)⟩

/-- Under (N), loss of symmetry forces two different points on one and the
same first regular level. The transverse one has a full good neighbourhood;
at the stopping point the physical product vanishes. -/
theorem strongQS_first_front_mixed_points_of_N {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a c : V} {R₂ : ℝ} (axis : a≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ a ⬝ᵥ (y-c)=0 ∧ (y-c) ⬝ᵥ (y-c)=R₂)
    (condition : NondegenerateFluxSurfaces Ω B u ψ)
    (fail : ∃ y∈closure Ω, variation (K a c) B y≠0 ∨ act (K a c) ψ y≠0) :
    let G := {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}
    ∃ (α : ℝ) (w z : V), let S := {x∈closure Ω | ψ x=ψ w}
      w∈S ∧ z∈S ∧ z≠w ∧ IsCompact S ∧ S⊆Ω ∧ (∀ x∈S, grad ψ x≠0) ∧
      0 < |ψ w-α| ∧ (∀ x∈closure Ω, |ψ x-α| < |ψ w-α| → G∈𝓝 x) ∧
      G∉𝓝 w ∧ (B w ⬝ᵥ u w)*alongB B w=0 ∧ G∈𝓝 z ∧ (B z ⬝ᵥ u z)*alongB B z≠0 := by
  intro G
  obtain ⟨α,w,wm,stop,compact,inner,regular,pos,lower,pass,bad⟩ :=
    strongQS_smooth_circular_first_front_transverse_germs dom equ qs axis rp circle fail
  obtain ⟨z,zm,level,factor,derivative⟩ := condition w (inner wm) (regular w wm)
  have product : (B z ⬝ᵥ u z)*alongB B z≠0 := mul_ne_zero factor derivative
  have crossed := pass z ⟨zm,level⟩ product
  have diff : z≠w := fun h => stop (h ▸ crossed)
  exact ⟨α,w,z,wm,⟨zm,level⟩,diff,compact,inner,regular,pos,lower,stop,bad,crossed,product⟩

#print axioms strongQS_first_front_mixed_points_of_N
#print axioms strongQS_transverse_regular_crossing
#print axioms strongQS_smooth_circular_first_front_transverse_germs
end QSR.Target
