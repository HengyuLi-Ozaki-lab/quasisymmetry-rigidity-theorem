import QSR.Release2.front_residuals.restrict_box
import QSR.Release2.front_coordinates.transverse_periodic
import QSR.Release2.mb.regular_surface

/-! A full generator circle meeting every magnetic orbit on the same level. -/
noncomputable section
namespace QSR.FrontResidual
open QSR.Target QSR.LocalJet QSR.TokamakTaylor QSR.FrontCoordinates QSR.FrontCoordinates.ActualChart
open QSR.Rotation QSR.RotationVariation QSR.MagneticOrbit QSR.CommutingFlows
open QSR.FrontPeriodic Set Filter Metric
open scoped ContDiff Topology NNReal

private theorem two_times {Ω S : Set V} {B u : Field} {p ψ : Scalar} 
    (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (ins : S⊆Ω) (reg : ∀ x∈S,grad ψ x≠0) (lev : ∀ x∈S,∀ y∈S,ψ x=ψ y)
    (sc : IsCompact S) (conn : IsPreconnected S) (f : CompleteMagneticGeneratorFlows S B u) (z x : S) :
    ∃ s t : ℝ,f.magnetic s (f.generator t z)=x := by
  let A (w : ℝ×ℝ) (z : S) := f.magnetic w.1 (f.generator w.2 z)
  have zero (z : S) : A 0 z=z := by simp [A,f.magnetic_zero,f.generator_zero]
  have plus (s t : ℝ×ℝ) (z : S) : A (s+t) z=A s (A t z) := by
    simp only [A,Prod.fst_add,Prod.snd_add,f.magnetic_add,f.generator_add]
    rw [f.commute t.1 s.2]
  have mag (z : S) (s t : ℝ) : HasDerivAt (fun r => (A (r,t) z : V)) (B (A (s,t) z)) s :=
    f.magnetic_ode (f.generator t z) s
  have gen (z : S) (s t : ℝ) : HasDerivAt (fun r => (A (s,r) z : V)) (u (A (s,t) z)) t := by
    simpa only [A,f.commute] using f.generator_ode (f.magnetic s z) t
  have cb x (h : x∈S) := (smoothAt_of_near eq.smoothB (subset_closure (ins h))).continuousAt
  have cu x (h : x∈S) := (smoothAt_of_near qs.smoothU (subset_closure (ins h))).continuousAt
  obtain ⟨mb,bb⟩ := sc.exists_bound_of_continuousOn fun x h => (cb x h).continuousWithinAt
  obtain ⟨mu,bu⟩ := sc.exists_bound_of_continuousOn fun x h => (cu x h).continuousWithinAt
  let M := max 0 (max mb mu)
  have vel (z : S) : HasStrictFDerivAt (fun v : V => (A (v 1,v 2) z : V)) (orbitPlane (B z) (u z)) 0 := by
    apply physical_orbit_velocity (f:=fun v => (A v z : V)) (z:V) (congrArg Subtype.val (zero z))
      (mag z) (gen z) (cb _ z.2) (cu _ z.2) M (le_max_left ..)
    exact fun v => ⟨(bb _ (A v z).2).trans ((le_max_left ..).trans (le_max_right ..)),
      (bu _ (A v z).2).trans ((le_max_right ..).trans (le_max_right ..))⟩
  obtain ⟨⟨s,t⟩,h⟩ := strongQS_orbit_transitive qs ins reg lev conn A zero plus vel z x
  exact ⟨s,t,h⟩

/-- Any two-sided physical zero germ on the entire central generator orbit
propagates to every point of the original regular magnetic surface. -/
theorem whole_surface_of_core {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ}
    {r : ℝ} {H : ℝ→ℝ} {F : Cyl→V} (ch : ActualChart Ω B u p ψ y J r H F)
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (iy : y∈Ω) (ry : grad ψ y≠0)
    (core : ∀ t : ℝ,{x | variation (K a o) B x=0 ∧ act (K a o) ψ x=0}∈𝓝 (periodicPosition F H (t,0))) :
    ∀ x∈closure Ω,ψ x=ψ y → {v | variation (K a o) B v=0 ∧ act (K a o) ψ v=0}∈𝓝 x := by
  let S := {x∈closure Ω | ψ x=ψ y}
  let E := periodicPosition F H
  have m : (0:ℝ×ℝ)∈ball 0 r := mem_ball_self ch.positive
  have In (t : ℝ) : E (t,0)∈S := by
    obtain ⟨i,_,l,_⟩ := ch.periodic_fields dom eq qs (q:=(t,0)) m
    exact ⟨subset_closure i,sub_eq_zero.mp (congrArg Prod.fst l)⟩
  obtain ⟨comp,ins,reg⟩ := tokamak_regular_level_geometry dom qs.flux iy ry
  obtain ⟨f⟩ := strongQS_regular_surface_commuting_flows dom eq qs iy ry
  let z : S := ⟨E (0,0),In 0⟩
  obtain ⟨_,U,_,_,su,cu,agree,_⟩ := physical_field_pair_complete dom eq qs iy ry
  obtain ⟨L,lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport cu su (by simp)
  have us x (ix : x∈Ω) := (smoothAt_of_near qs.smoothU (subset_closure ix)).of_le (show (1:WithTop ℕ∞)≤∞ by simp)
  have sr : ContDiffOn ℝ ∞ (fun w : ℝ×ℝ => H w.1) (ball 0 r) := fun _ hw => (ch.return_smoothAt hw).contDiffWithinAt
  obtain ⟨_,_,_,der⟩ := normalized_flow_extension ch.patch us ch.smooth sr ch.returns
  have P : H 0≠0 := (ch.returns 0 m).1.ne'
  let γ := fun t : ℝ => E (t/(H 0),0)
  have dγ (t : ℝ) : HasDerivAt γ (U (γ t)) t := by
    have d := ((der 0 m (t/H 0)).2).scomp t ((hasDerivAt_id t).div_const (H 0))
    change HasDerivAt γ ((1/H 0) • (H 0 • u (γ t))) t at d
    rw [smul_smul,one_div,inv_mul_cancel₀ P,one_smul] at d
    rwa [(agree _ (In _)).2.self_of_nhds]
  have dg (t : ℝ) : HasDerivAt (fun s => (f.generator s z : V)) (U (f.generator t z)) t := by
    rw [(agree _ (f.generator t z).2).2.self_of_nhds]
    exact f.generator_ode z t
  have init : γ 0=(f.generator 0 z : V) := by simp [γ,f.generator_zero,z]
  have same := ODE_solution_unique_univ (v:=fun _ => U) (s:=fun _ => univ) (fun _ => lip.lipschitzOnWith)
    (fun t => ⟨dγ t,mem_univ _⟩) (fun t => ⟨dg t,mem_univ _⟩) init
  intro x hx xy
  obtain ⟨s,t,hit⟩ := two_times eq qs ins reg (fun _ h _ j => h.2.trans j.2.symm) comp
    (strongQS_regular_flux_surface_pathConnected dom eq qs iy ry).isConnected.isPreconnected f z ⟨x,hx,xy⟩
  let w := f.generator t z
  have st : {v | variation (K a o) B v=0 ∧ act (K a o) ψ v=0}∈𝓝 (w : V) := by
    rw [←show γ t=(w:V) from congrFun same t]
    exact core _
  have good := strongQS_magnetic_line_zero_germ dom eq qs a o (γ:=fun v => (f.magnetic v w : V))
    (fun v => ⟨ins (f.magnetic v w).2,reg _ (f.magnetic v w).2⟩) (f.magnetic_ode w) 0 s
    (by simpa only [f.magnetic_zero] using st)
  change {v | variation (K a o) B v=0 ∧ act (K a o) ψ v=0}∈𝓝 (f.magnetic s w : V) at good
  rwa [show f.magnetic s w=⟨x,hx,xy⟩ from hit] at good

#print axioms whole_surface_of_core
end QSR.FrontResidual
