import QSR.Release2.mb.b_transport
import QSR.Release2.ma.t2_regular_crossing

/-! A physical interior zero ball can be crossed wherever the original field
B is transverse to its boundary sphere. -/
noncomputable section
set_option autoImplicit false
namespace QSR.MagneticCrossing
open QSR.LocalJet QSR.Target QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.TokamakInterfaceWeight QSR.TokamakInterfaceTransportJet QSR.TokamakInterfaceBall
open QSR.TokamakRellich Set Matrix Filter Finset
open scoped Topology ContDiff
open private length_sq length_cont from QSR.TokamakRadialPhase

/-- Uniform first-jet transport control for the fixed physical rotation on an
open patch. Both transport fields used below satisfy it on the original input. -/
def LocalFluxTransport (B : Field) (p ψ : Scalar) (a c z : V) (Y : Field) : Prop :=
  let f := fun (i : Fin 3) y => corrected (K a c) B p y i
  let v := fun j => fluxJet j (act (K a c) ψ)
  ∃ (T : Set V) (L : ℝ), IsOpen T ∧ z∈T ∧ 0<L ∧ ContDiffOn ℝ ∞ Y T ∧
    ∀ x∈T, squares (fun j => act Y (v j)) x≤L*upper f v x

private theorem magnetic_control {Ω : Set V} {B u : Field} {p ψ : Scalar} {z : V}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (inside : z∈Ω) (a c : V) : LocalFluxTransport B p ψ a c z B := by
  obtain ⟨T,L,op,mem,sub,lp,est⟩ := magnetic_transport_squares dom equ qs inside
  exact ⟨T,L,op,mem,lp,fun x hx => (smoothAt_of_near equ.smoothB (subset_closure (sub hx))).contDiffWithinAt,est a c⟩

private theorem pressure_control {Ω : Set V} {B u : Field} {p ψ : Scalar} {z : V}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (inside : z∈Ω) (regular : grad ψ z≠0) (a c : V) :
    LocalFluxTransport B p ψ a c z (fun y => B y ×₃ grad (totalPressure p B) y) := by
  obtain ⟨T,L,op,mem,_,lp,sm,_,_,_,est⟩ := physical_regular_system dom equ qs inside regular a c
  exact ⟨T,L,op,mem,zero_lt_one.trans_le lp,sm,fun x hx => (est x hx).2⟩

/-- Two-sided continuation for a smooth nonnegative defining function with
known strict sublevel. At a regular physical point only transversality of the
actual magnetic field to this defining function enters. -/
theorem coupled_sublevel_crossing {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (a c : V) {z : V} (inside : z∈Ω) (regular : grad ψ z≠0)
    {Y : Field} (control : LocalFluxTransport B p ψ a c z Y)
    {h : Scalar} (smoothH : ContDiffAt ℝ ∞ h z) (nonneg : ∀ x, 0≤h x)
    (trans : act Y h z≠0)
    (known : ∀ y, h y<h z → {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∈𝓝 y) :
    {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∈𝓝 z := by
  classical
  let G := {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}
  let Z := Y
  let f := fun (i : Fin 3) y => corrected (K a c) B p y i
  let v := fun j => fluxJet j (act (K a c) ψ)
  obtain ⟨E,H₀,oe,ze,ed,h0,_,ef,ev,ereg,esys⟩ := physical_regular_system dom equ qs inside regular a c
  obtain ⟨T,L,ot,zt,hp,ys,trSys⟩ := control
  let O := E∩T
  have op : IsOpen O := oe.inter ot
  have mem : z∈O := ⟨ze,zt⟩
  have od : O⊆Ω := fun _ hx => ed hx.1
  let H := H₀+L
  have hH : 1≤H := by dsimp only [H]; linarith only [hp,h0]
  have sZ : ContDiffOn ℝ ∞ Z O := ys.mono inter_subset_right
  have sf (i : Fin 3) : ContDiffOn ℝ ∞ (f i) O := (ef i).mono inter_subset_left
  have sv (j : Option (Fin 3)) : ContDiffOn ℝ ∞ (v j) O := (ev j).mono inter_subset_left
  have reg (x : V) (hx : x∈O) : grad ψ x≠0 := ereg x hx.1
  have lap (x : V) (hx : x∈O) : squares (fun i => tokamakLaplacian (f i)) x≤H*lower f v x := by
    have left := (esys x hx.1).1
    have sign : 0≤lower f v x := nonneg_of_mul_nonneg_right
      ((sum_nonneg (s:=univ) fun _ _ => sq_nonneg _).trans left) (zero_lt_one.trans_le h0)
    exact left.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp.le) sign)
  have tr (x : V) (hx : x∈O) : squares (fun j => act Y (v j)) x≤H*upper f v x := by
    have right := trSys x hx.2
    have sign : 0≤upper f v x := nonneg_of_mul_nonneg_right
      ((sum_nonneg (s:=univ) fun _ _ => sq_nonneg _).trans right) hp
    exact right.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans h0)) sign)
  obtain ⟨offset,_,pos,small,transverse,inner,rim⟩ := transverse_ball_phase smoothH trans (by norm_num : (0:ℝ)<1)
  let o := z-offset • grad h z
  let R := 2*cartLength (z-o)
  have ball : FluxBall univ G h Y z 0 o R := by
    refine ⟨pos,rfl,transverse,?_,?_⟩
    · intro x disk
      refine ⟨mem_univ _,fun distinct => known x (inner x ?_ distinct)⟩
      simpa only [R,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] using disk
    · filter_upwards [rim] with x hr
      exact ⟨mem_univ _,hr.1,hr.2.1,fun outer => hr.2.2 (by simpa [abs_of_nonneg (nonneg _)] using outer)⟩
  have center : z∈annulus o R := ⟨ball.cutoff.self_of_nhds.2.1,ball.cutoff.self_of_nhds.2.2.1⟩
  have zSmooth : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ Z x := by
    filter_upwards [op.mem_nhds mem] with x hx
    exact (sZ x hx).contDiffAt (op.mem_nhds hx)
  obtain ⟨W,k,t,ow,zw,ann,kp,_,carleman⟩ := common_weight_patch ball.positive small center zSmooth ball.transverse
  obtain ⟨ρ,_,gap,compact,smooth,one,sub,_,high,_⟩ :=
    ball.cutoff_in_patch (P:=O∩W) ((op.inter ow).mem_nhds ⟨mem,zw⟩) (fun y _ below => known y (by simpa [abs_of_nonneg (nonneg _)] using below))
  let χ := tokamakRadialCutoff z ρ
  let b := interfacePhase o R z-ρ^2/(8*R^2)
  have inO : tsupport χ⊆O := sub.trans inter_subset_left
  have inW : tsupport χ⊆W := sub.trans inter_subset_right
  have zcont (x : V) (hx : x∈O) : ContinuousAt Z x := ((sZ x hx).contDiffAt (op.mem_nhds hx)).continuousAt
  obtain ⟨e,remainder⟩ := cutoff_system (Z:=Z) (f:=f) (v:=v) op
    (fun i x hx => (sf i x hx).contDiffAt (op.mem_nhds hx)) (fun i x hx => (sv i x hx).contDiffAt (op.mem_nhds hx))
    zcont lap tr smooth compact inO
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


theorem magnetic_sublevel_crossing {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (a c : V) {z : V} (inside : z∈Ω) (regular : grad ψ z≠0)
    {h : Scalar} (smoothH : ContDiffAt ℝ ∞ h z) (nonneg : ∀ x, 0≤h x)
    (trans : act B h z≠0)
    (known : ∀ y, h y<h z → {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∈𝓝 y) :
    {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∈𝓝 z := by
  exact coupled_sublevel_crossing dom equ qs a c inside regular (magnetic_control dom equ qs inside a c)
    smoothH nonneg trans known

theorem pressure_sublevel_crossing {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (a c : V) {z : V} (inside : z∈Ω) (regular : grad ψ z≠0)
    {h : Scalar} (smoothH : ContDiffAt ℝ ∞ h z) (nonneg : ∀ x, 0≤h x)
    (trans : act (fun y => B y ×₃ grad (totalPressure p B) y) h z≠0)
    (known : ∀ y, h y<h z → {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∈𝓝 y) :
    {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∈𝓝 z := by
  exact coupled_sublevel_crossing dom equ qs a c inside regular (pressure_control dom equ qs inside regular a c)
    smoothH nonneg trans known

/-- Euclidean-ball contact criterion. Both the defining quadratic and its
magnetic derivative are computed using the physical Cartesian metric. -/
theorem coupled_tangent_ball_crossing {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (a c : V) {o z : V} (inside : z∈Ω) (regular : grad ψ z≠0)
    {Y : Field} (control : LocalFluxTransport B p ψ a c z Y)
    (trans : Y z ⬝ᵥ (z-o)≠0)
    (known : ∀ y, cartLength (y-o)<cartLength (z-o) →
      {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∈𝓝 y) :
    {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∈𝓝 z := by
  let e : Field := fun x => x-o
  let h : Scalar := fun x => e x ⬝ᵥ e x
  have se : ContDiff ℝ ∞ e := contDiff_id.sub contDiff_const
  have sh : ContDiff ℝ ∞ h := (dotCLM.contDiff.comp se).clm_apply se
  have nonneg (x : V) : 0≤h x := by
    change 0≤(x-o) ⬝ᵥ (x-o)
    rw [←length_sq]; exact sq_nonneg _
  have der : act Y h z = 2*(Y z ⬝ᵥ (z-o)) := by
    change fderiv ℝ (fun y => e y ⬝ᵥ e y) z (Y z) = _
    rw [eval_strength (se.contDiffAt.differentiableAt (by simp)),eval_fieldJet]
    have de : fderiv ℝ e z (Y z)=Y z := by simp [e,fderiv_sub_const]
    rw [de,dotProduct_comm]
  apply coupled_sublevel_crossing dom equ qs a c inside regular control sh.contDiffAt nonneg
    (der.symm ▸ mul_ne_zero (by norm_num : (2:ℝ)≠0) trans)
  intro y hy
  apply known
  change (y-o) ⬝ᵥ (y-o) < (z-o) ⬝ᵥ (z-o) at hy
  rw [←length_sq,←length_sq] at hy
  exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp hy

theorem magnetic_tangent_ball_crossing {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (a c : V) {o z : V} (inside : z∈Ω) (regular : grad ψ z≠0)
    (trans : B z ⬝ᵥ (z-o)≠0)
    (known : ∀ y, cartLength (y-o)<cartLength (z-o) →
      {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∈𝓝 y) :
    {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∈𝓝 z := by
  exact coupled_tangent_ball_crossing dom equ qs a c inside regular (magnetic_control dom equ qs inside a c) trans known

theorem pressure_tangent_ball_crossing {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (a c : V) {o z : V} (inside : z∈Ω) (regular : grad ψ z≠0)
    (trans : (B z ×₃ grad (totalPressure p B) z) ⬝ᵥ (z-o)≠0)
    (known : ∀ y, cartLength (y-o)<cartLength (z-o) →
      {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∈𝓝 y) :
    {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∈𝓝 z := by
  exact coupled_tangent_ball_crossing dom equ qs a c inside regular (pressure_control dom equ qs inside regular a c) trans known

/-- On an interior Euclidean ball, pointwise symmetry is enough: failure of a
two-sided symmetry germ at a regular contact forces magnetic tangency. -/
theorem coupled_bad_ball_contact_tangent {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (a c : V) {o z : V} (inside : z∈Ω) (regular : grad ψ z≠0)
    {Y : Field} (control : LocalFluxTransport B p ψ a c z Y)
    (ball : ∀ y, cartLength (y-o)<cartLength (z-o) →
      variation (K a c) B y=0 ∧ act (K a c) ψ y=0)
    (bad : {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∉𝓝 z) :
    Y z ⬝ᵥ (z-o)=0 := by
  by_contra trans
  apply bad (coupled_tangent_ball_crossing dom equ qs a c inside regular control trans ?_)
  intro y hy
  filter_upwards [(length_cont o).continuousAt.eventually (Iio_mem_nhds hy)] with x hx
  exact ball x hx

theorem magnetic_bad_ball_contact_tangent {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (a c : V) {o z : V} (inside : z∈Ω) (regular : grad ψ z≠0)
    (ball : ∀ y, cartLength (y-o)<cartLength (z-o) →
      variation (K a c) B y=0 ∧ act (K a c) ψ y=0)
    (bad : {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∉𝓝 z) :
    B z ⬝ᵥ (z-o)=0 := by
  exact coupled_bad_ball_contact_tangent dom equ qs a c inside regular (magnetic_control dom equ qs inside a c) ball bad

theorem pressure_bad_ball_contact_tangent {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (a c : V) {o z : V} (inside : z∈Ω) (regular : grad ψ z≠0)
    (ball : ∀ y, cartLength (y-o)<cartLength (z-o) →
      variation (K a c) B y=0 ∧ act (K a c) ψ y=0)
    (bad : {x : V | variation (K a c) B x=0 ∧ act (K a c) ψ x=0}∉𝓝 z) :
    (B z ×₃ grad (totalPressure p B) z) ⬝ᵥ (z-o)=0 := by
  exact coupled_bad_ball_contact_tangent dom equ qs a c inside regular (pressure_control dom equ qs inside regular a c) ball bad

#print axioms coupled_sublevel_crossing
#print axioms coupled_tangent_ball_crossing
#print axioms coupled_bad_ball_contact_tangent
#print axioms pressure_sublevel_crossing
#print axioms pressure_tangent_ball_crossing
#print axioms pressure_bad_ball_contact_tangent
#print axioms magnetic_bad_ball_contact_tangent
#print axioms magnetic_sublevel_crossing
#print axioms magnetic_tangent_ball_crossing
end QSR.MagneticCrossing
