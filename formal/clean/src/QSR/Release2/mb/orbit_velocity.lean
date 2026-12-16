import QSR.Release2.mb.orbit_surface

/-! Joint strict differentiability in the two time parameters follows from
uniformly bounded physical velocities and the one-dimensional ODEs. -/
noncomputable section
namespace QSR.MagneticOrbit
open QSR.LocalJet QSR.Target Set Filter Metric Asymptotics
open scoped Topology ContDiff

private theorem chord {I : Set ℝ} (cv : Convex ℝ I) {f b : ℝ → V} {v : V} {e : ℝ}
    (ode : ∀ t ∈ I, HasDerivAt f (b t) t) (bound : ∀ t ∈ I, ‖b t-v‖≤e)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : ‖f t-f s-(t-s) • v‖ ≤ e*‖t-s‖ := by
  have der (q : ℝ) (hq : q ∈ I) : HasDerivAt (fun z => f z-z • v) (b q-v) q := by
    simpa using (ode q hq).sub ((hasDerivAt_id q).smul_const v)
  have h := cv.norm_image_sub_le_of_norm_hasDerivWithin_le (fun q h => (der q h).hasDerivWithinAt) bound hs ht
  convert h using 2
  module

private theorem patch {f : ℝ×ℝ → V} {B u : Field} {I J : Set ℝ} (ci : Convex ℝ I) (cj : Convex ℝ J)
    (db : ∀ s t, HasDerivAt (fun z => f (z,t)) (B (f (s,t))) s)
    (du : ∀ s t, HasDerivAt (fun z => f (s,z)) (u (f (s,t))) t)
    {a b : V} {e : ℝ} (ep : 0≤e)
    (bound : ∀ s ∈ I, ∀ t ∈ J, ‖B (f (s,t))-a‖≤e ∧ ‖u (f (s,t))-b‖≤e)
    {p q : V} (pi : p 1 ∈ I) (qi : q 1 ∈ I) (pj : p 2 ∈ J) (qj : q 2 ∈ J) :
    ‖f (p 1,p 2)-f (q 1,q 2)-orbitPlane a b (p-q)‖ ≤ (2*e)*‖p-q‖ := by
  have d1 := chord ci (f:=fun z => f (z,p 2)) (v:=a) (fun s _ => db s (p 2))
    (fun s hs => (bound s hs _ pj).1) qi pi
  have d2 := chord cj (f:=fun t => f (q 1,t)) (v:=b) (fun t _ => du (q 1) t)
    (fun t ht => (bound _ qi t ht).2) qj pj
  have e1 : ‖p 1-q 1‖ ≤ ‖p-q‖ := norm_le_pi_norm (p-q) 1
  have e2 : ‖p 2-q 2‖ ≤ ‖p-q‖ := norm_le_pi_norm (p-q) 2
  have h := (norm_add_le _ _).trans (add_le_add d1 d2)
  have eqn : f (p 1,p 2)-f (q 1,q 2)-orbitPlane a b (p-q) =
      (f (p 1,p 2)-f (q 1,p 2)-(p 1-q 1) • a)+(f (q 1,p 2)-f (q 1,q 2)-(p 2-q 2) • b) := by
    simp [orbitPlane]; module
  rw [eqn]
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left e1 ep,mul_le_mul_of_nonneg_left e2 ep])

/-- On a compact regular surface bounded velocities give continuity jointly in
time. Continuous physical fields then give strict differentiability, even if
smooth dependence of either flow on its initial position is unavailable. -/
theorem physical_orbit_velocity {f : ℝ×ℝ → V} {B u : Field} (x : V) (zero : f 0=x)
    (db : ∀ s t, HasDerivAt (fun z => f (z,t)) (B (f (s,t))) s)
    (du : ∀ s t, HasDerivAt (fun z => f (s,z)) (u (f (s,t))) t)
    (cb : ContinuousAt B x) (cu : ContinuousAt u x)
    (M : ℝ) (mp : 0≤M) (bounded : ∀ v, ‖B (f v)‖≤M ∧ ‖u (f v)‖≤M) :
    HasStrictFDerivAt (fun v : V => f (v 1,v 2)) (orbitPlane (B x) (u x)) 0 := by
  let F := fun v : V => f (v 1,v 2)
  have bd (s t : ℝ) : ‖B (f (s,t))-0‖≤M ∧ ‖u (f (s,t))-0‖≤M := by simpa using bounded (s,t)
  have glob (p q : V) : ‖F p-F q‖ ≤ (2*M)*‖p-q‖ := by
    simpa [F,orbitPlane] using patch (I:=univ) (J:=univ) convex_univ convex_univ db du mp
      (fun s _ t _ => bd s t) (p:=p) (q:=q) trivial trivial trivial trivial
  let C : NNReal := ⟨2*M,by positivity⟩
  have lip : LipschitzWith C F := lipschitzWith_iff_dist_le_mul.mpr
    (fun p q => by simpa only [C,dist_eq_norm] using glob p q)
  have cf : Continuous F := lip.continuous
  have z0 : F 0=x := by simpa [F] using zero
  have orig : Tendsto F (𝓝 0) (𝓝 x) := z0 ▸ cf.continuousAt.tendsto
  apply HasStrictFDerivAt.of_isLittleO
  apply isLittleO_iff.mpr
  intro ε pos
  have nh (v : V) : ball v (ε/2) ∈ 𝓝 v := ball_mem_nhds v (by positivity)
  have ev := (orig.eventually (cb.tendsto (nh _))).and (orig.eventually (cu.tendsto (nh _)))
  obtain ⟨r,rp,small⟩ := Metric.mem_nhds_iff.mp ev
  let I : Set ℝ := ball 0 r
  have cv := convex_ball (0:ℝ) r
  have bb (s t : ℝ) (hs : s ∈ I) (ht : t ∈ I) :
      ‖B (f (s,t))-B x‖ ≤ ε/2 ∧ ‖u (f (s,t))-u x‖ ≤ ε/2 := by
    let v : V := ![0,s,t]
    have vm : v ∈ ball (0:V) r := by
      rw [mem_ball_zero_iff,pi_norm_lt_iff rp]
      intro i; fin_cases i
      · simpa [v] using rp
      · simpa [v,I,mem_ball_zero_iff] using hs
      · simpa [v,I,mem_ball_zero_iff] using ht
    have same : F v = f (s,t) := rfl
    have h := small vm
    constructor
    · simpa only [dist_eq_norm,same] using (show dist (B (F v)) (B x)<ε/2 from h.1).le
    · simpa only [dist_eq_norm,same] using (show dist (u (F v)) (u x)<ε/2 from h.2).le
  have ni : I ∈ 𝓝 (0:ℝ) := ball_mem_nhds _ rp
  have e (i : Fin 3) (l : V×V → V) (cl : Continuous l) (lz : l 0 = 0) :
      ∀ᶠ v in 𝓝 (0:V×V), (l v) i ∈ I := by
    have cont := ((continuous_apply i).comp cl).continuousAt (x:=(0:V×V))
    exact cont.tendsto (by simpa [lz] using ni)
  filter_upwards [e 1 Prod.fst continuous_fst rfl,e 1 Prod.snd continuous_snd rfl,
    e 2 Prod.fst continuous_fst rfl,e 2 Prod.snd continuous_snd rfl] with v va vb vc vd
  simpa only [show 2*(ε/2)=ε by ring] using patch cv cv db du (half_pos pos).le (fun s hs t ht => bb s t hs ht) va vb vc vd

#print axioms physical_orbit_velocity
end QSR.MagneticOrbit
