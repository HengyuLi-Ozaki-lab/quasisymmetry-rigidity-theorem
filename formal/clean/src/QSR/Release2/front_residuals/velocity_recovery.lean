import QSR.Release2.front_residuals.velocity_germs

/-! Peel off all four vanished tests on a complete angle circle. A radial
neighborhood controls the radial derivative present on the right side of the
compact trace inequality. -/
noncomputable section
namespace QSR.FrontVelocity
open QSR.Target QSR.LocalJet QSR.FrontInvariant QSR.FrontCoordinates QSR.FrontCoordinates.ActualChart
open QSR.FrontCutoff QSR.FrontCarleman QSR.FrontBox QSR.FrontVolume QSR.TokamakTaylor
open QSR.Rotation QSR.RotationVariation QSR.FrontPeriodic QSR.ProjectedTransport QSR.FrontGreen
open Filter Function Set Metric Matrix
open scoped Topology ContDiff
open private angle_der from QSR.Release2.circle_front_linear.circle_energy
open private energy_nonneg from QSR.Release2.front_coupling.green_source

variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J J' : Set ℝ} {r s : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}

private theorem zero_circle (δ : Loop 1) {v : ℝ} (h : energy 1 δ.val v≤0) (t : ℝ) : δ (v,t)=0 := by
  let θ := toIcoMod (p:=(1:ℝ)) zero_lt_one 0 t
  let k := toIcoDiv (p:=(1:ℝ)) zero_lt_one 0 t
  have sum : θ+k • (1:ℝ)=t := toIcoMod_add_toIcoDiv_zsmul .. 
  have eq := (δ.period v).zsmul k θ
  change δ (v,θ+k•(1:ℝ))=δ (v,θ) at eq
  rw [sum] at eq
  rw [eq]
  by_contra nz
  have pos := intervalIntegral.integral_pos (f:=fun z => (δ (v,z))^2) zero_lt_one
    ((δ.trace_cont v).pow 2).continuousOn (fun _ _ => sq_nonneg _)
    ⟨θ,Ico_subset_Icc_self (toIcoMod_mem_Ico' zero_lt_one t),sq_pos_of_ne_zero nz⟩
  exact (not_lt_of_ge h) pos

private theorem data_energy_vanish {U : Fin 3→Loop 1} {v : QSR.FrontGreen.Cyl} {s : ℝ}
    (uz : ∀ᶠ w in 𝓝 s, ∀ t i, U i (w,t)=0) (vz : ∀ t,v (s,t)=0) : dataEnergy 1 U v s=0 := by
  have sv := uz.self_of_nhds
  have rd (i : Fin 3) (t : ℝ) : dr (U i).val (s,t)=0 := by
    have e : (fun w => U i (w,t))=ᶠ[𝓝 s] fun _ => 0 := uz.mono fun w hz => hz t i
    rw [dr,e.deriv_eq,deriv_const]
  have dt (i : Fin 3) (t : ℝ) : (U i).dt.val (s,t)=0 := by
    have e : (fun z => U i (s,z))=fun _ => 0 := funext fun z => sv z i
    rw [show (U i).dt.val (s,t)=deriv (fun z => U i (s,z)) t from (angle_der (U i).smooth s t).deriv.symm,e,deriv_const]
  have z {k : QSR.FrontGreen.Cyl} (hk : ∀ z,k (s,z)=0) : energy 1 k s=0 := by simp [energy,hk]
  simp only [dataEnergy,firstEnergy,z vz,z (fun t => sv t _),z (rd _),z (dt _),add_zero,
    Finset.sum_const_zero]

/-- A local radial band of zero physical U and one circle of zero reconstructed
velocity force both original rotation variations to vanish on that entire circle. -/
theorem recover_original_circle (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) {l k : ℝ}
    (hl : l∈around (totalPressure p B y) (f.b/2)) (hk : k∈around (ψ y) (f.b/2))
    (uz : ∀ᶠ w in 𝓝 k,∀ t i, f.cartesianU dom eq qs l i (w,t)=0)
    (vz : ∀ t, (f.data l).vel zero_lt_one (k,t)=0) (t : ℝ) :
    let x := pressureSlice F H (ψ y) (l-totalPressure p B y) (k,t)
    act (K a o) ψ x=0 ∧ variation (K a o) B x=0 := by
  have band : Icc k k⊆around (ψ y) (f.b/2) := fun x hx => (le_antisymm hx.2 hx.1) ▸ hk
  obtain ⟨_,_,_,_,M,_,est⟩ := f.compact_physical_estimates dom eq qs (isCompact_singleton (x:=l))
    (singleton_subset_iff.mpr hl) band
  have j := (est l (mem_singleton _) k (left_mem_Icc.mpr le_rfl)).2.2
  rw [data_energy_vanish uz vz,mul_zero] at j
  have eδ : energy 1 (f.data l).delta.val k≤0 := by
    linarith only [j,energy_nonneg zero_lt_one (f.data l).delta.dr.val k,
      energy_nonneg zero_lt_one (f.data l).delta.dt.val k,
      energy_nonneg zero_lt_one (fun q => deriv (fun ξ => act (K a o) ψ (pressureSlice F H (ψ y) (ξ-totalPressure p B y) q)) l) k]
  have hz := zero_circle _ eδ t
  have sm := (half_lt_self f.bp).le
  obtain ⟨ct,cx,_,_,_⟩ := f.charts l (around_mono _ sm hl)
  let q := (k,t)
  have dk : act (K a o) ψ (ct.x q)=0 := (ct.deltaTrace q (around_mono _ sm hk)).symm.trans hz
  have cp := ((ct.regular q (around_mono _ sm hk)).self_of_nhds).dp
  have kp : act (K a o) p (ct.x q)=0 := by
    change fderiv ℝ p _ _=0
    rw [cp,ContinuousLinearMap.smul_apply]; change _ * act (K a o) ψ _=0; rw [dk,mul_zero]
  have U0 : corrected (K a o) B p (ct.x q)=0 := by
    funext i
    rw [cx]
    exact (f.cartesian_samples dom eq qs hl (q:=q) hk i).1.symm.trans (uz.self_of_nhds t i)
  rw [corrected,kp,zero_div,zero_smul,add_zero] at U0
  exact cx ▸ And.intro dk U0

/-- Pull the vanishing of the four physical tests back through the same chart and
cancel the nonzero cutoff. The known external angular continuation is unnecessary
because the hypothesis already ranges over complete physical circles. -/
theorem PhysicalTests.peel_complete_circle {f : PhysicalFamily ch a o} {O D α h hp}
    (w : PhysicalTests f O D s α h hp) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {l k : ℝ} (hl : l∈around (totalPressure p B y) (f.b/2)) (hk : k∈around (ψ y) (f.b/2))
    (inside : (k-ψ y,l-totalPressure p B y)∈ball (0:ℝ×ℝ) s)
    (nonzero : tagBump h hp (k-ψ y,l-totalPressure p B y)≠0)
    (fields : ∀ᶠ x in 𝓝 k,∀ t i,w.field i (pressureSlice F H (ψ y) (l-totalPressure p B y) (x,t))=0)
    (speed : ∀ t,w.speed (pressureSlice F H (ψ y) (l-totalPressure p B y) (k,t))=0) (t : ℝ) :
    let x := pressureSlice F H (ψ y) (l-totalPressure p B y) (k,t)
    act (K a o) ψ x=0 ∧ variation (K a o) B x=0 := by
  let labels := fun x : ℝ => (x-ψ y,l-totalPressure p B y)
  have c : Continuous labels := (continuous_id.sub continuous_const).prodMk continuous_const
  have cn : Continuous (fun x => tagBump h hp (labels x)) := ((tagBump h hp).contDiff (n:=1)).continuous.comp c
  have side : ∀ᶠ x in 𝓝 k, labels x∈ball (0:ℝ×ℝ) s := c.continuousAt.eventually (isOpen_ball.mem_nhds inside)
  have gate : ∀ᶠ x in 𝓝 k, tagBump h hp (labels x)≠0 := cn.continuousAt.eventually_ne nonzero
  apply recover_original_circle f dom eq qs hl hk _ _ t
  · filter_upwards [side,gate,fields,(isOpen_Ioo.mem_nhds hk)] with x hx nx fx rx
    intro θ i
    let q : Param := (θ,labels x)
    have e := (w.fieldGerm q hx i).self_of_nhds
    change w.field i (pressureSlice F H (ψ y) (l-totalPressure p B y) (x,θ))=
      tagBump h hp (labels x)*corrected (K a o) B p (pressureSlice F H (ψ y) (l-totalPressure p B y) (x,θ)) i at e
    rw [fx θ i] at e
    exact (f.cartesian_samples dom eq qs hl (q:=(x,θ)) rx i).1.trans ((mul_eq_zero.mp e.symm).resolve_left nx)
  · intro θ
    let q : Param := (θ,labels k)
    have e := (w.speedGerm q inside).self_of_nhds
    change w.speed (pressureSlice F H (ψ y) (l-totalPressure p B y) (k,θ))=
      tagBump h hp (labels k)*velocity f q at e
    rw [speed θ] at e
    have v := (mul_eq_zero.mp e.symm).resolve_left nonzero
    simpa [q,labels,velocity] using v

#print axioms PhysicalTests.peel_complete_circle
#print axioms recover_original_circle
end QSR.FrontVelocity
