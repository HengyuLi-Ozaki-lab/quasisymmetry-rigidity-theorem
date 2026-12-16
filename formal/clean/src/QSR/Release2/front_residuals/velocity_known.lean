import QSR.Release2.front_residuals.velocity_joint

/-! Vanishing of the nonlocal angular reconstruction on an open band of
complete circles on the already symmetric side. -/
noncomputable section
namespace QSR.FrontVelocity
open QSR.ProjectedTransport QSR.FrontInvariant QSR.FrontPeriodic QSR.RotationVariation QSR.Rotation
open QSR.Target QSR.LocalJet QSR.FrontCoordinates QSR.TokamakTaylor Matrix Function Filter Set
open scoped Topology ContDiff
open private radial_der angle_der from QSR.Release2.circle_front_linear.circle_energy

private def Van (I : Set ℝ) (f : Loop 1) := ∀ s∈I, ∀ t, f (s,t)=0
private theorem vanSub {I : Set ℝ} {f g : Loop 1} (hf : Van I f) (hg : Van I g) : Van I (f.sub g) :=
  fun r hr t => by change f (r,t)-g (r,t)=0; rw [hf r hr t,hg r hr t,sub_zero]
private theorem vanAdd {I : Set ℝ} {f g : Loop 1} (hf : Van I f) (hg : Van I g) : Van I (f.add g) :=
  fun r hr t => by change f (r,t)+g (r,t)=0; rw [hf r hr t,hg r hr t,add_zero]
private theorem vanScale {I : Set ℝ} {f : Loop 1} (hf : Van I f) (k : ℝ→ℝ) (hs : ContDiff ℝ ∞ k) :
    Van I (Loop.scale k hs f) := fun r hr t => by change k r*f (r,t)=0; rw [hf r hr t,mul_zero]
private theorem vanProj {I : Set ℝ} {f : Loop 1} (hf : Van I f) : Van I f.proj := by
  intro r hr t
  change f (r,t)-(∫ z in (0:ℝ)..1,f (r,z))/1=0
  simp [hf r hr]
private theorem vanGreen {I : Set ℝ} {f : Loop 1} (hf : Van I f) (a b : ℝ→ℝ) (sa : ContDiff ℝ ∞ a)
    (sb : ContDiff ℝ ∞ b) (an : ∀ r,a r≠0) : Van I (Loop.green zero_lt_one a b sa sb an f) := by
  intro r hr t
  change (∫ z in (0:ℝ)..1,QSR.CircleInverse.weight (b r) z*f (r,t+z))/(a r*QSR.CircleInverse.weight (b r) 1)=0
  simp [hf r hr]
private theorem vanDr {I : Set ℝ} (op : IsOpen I) {f : Loop 1} (hf : Van I f) : Van I f.dr := by
  intro r hr t
  have g : (fun s => f (s,t)) =ᶠ[𝓝 r] (fun _ => 0) := by
    filter_upwards [op.mem_nhds hr] with s hs using hf s hs t
  rw [show f.dr (r,t)=deriv (fun s => f (s,t)) r from (radial_der f.smooth r t).deriv.symm,g.deriv_eq,deriv_const]
private theorem vanDt {I : Set ℝ} {f : Loop 1} (hf : Van I f) : Van I f.dt := by
  intro r hr t
  have e : (fun s => f (r,s)) = (fun _ => 0) := funext (hf _ hr)
  rw [show f.dt (r,t)=deriv (fun s => f (r,s)) t from (angle_der f.smooth r t).deriv.symm,e,deriv_const]

theorem zero_velocity_of_zero_traces (d : Data 1) {I : Set ℝ} (op : IsOpen I)
    (raw : ∀ r∈I,∀ t, d.delta (r,t)=0 ∧ d.s (r,t)=0 ∧ d.innerU (r,t)=0 ∧ d.transverseU (r,t)=0) :
    ∀ r∈I,∀ t, d.vel zero_lt_one (r,t)=0 := by
  have bs : Van I d.bs := vanScale (fun r h t => (raw r h t).2.1) _ _
  have eta : Van I d.eta := vanAdd (fun r h t => (raw r h t).1) bs
  have H₀ : Van I d.H₀ := vanSub (vanSub (vanScale (fun r h t => (raw r h t).2.2.2) _ _) (fun r h t => (raw r h t).2.2.1))
    (vanScale bs _ _)
  have G : Van I (d.G zero_lt_one) := vanGreen (vanProj H₀) _ _ _ _ _
  have n : Van I (d.n zero_lt_one) := vanSub (vanProj eta) G
  have force : Van I (d.F zero_lt_one) := vanSub (vanProj (vanDr op bs)) (vanDr op G)
  have amp : Van I (d.amp zero_lt_one) := vanGreen (vanSub force (vanDr op n)) _ _ _ _ _
  exact vanSub (vanScale (vanDt amp) _ _) force

variable {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
  {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}

/-- No vanishing trace or Green source is assumed. The flux profile converts Kψ=0
into Kp=0, so the full Cartesian corrected field and all four angular inputs vanish. -/
theorem physical_velocity_known (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p)
    (qs : StrongQS Ω B p ψ u) (α : ℝ)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    {l : ℝ} (hl : l∈around (totalPressure p B y) f.b) {s : ℝ} (hs : s∈around (ψ y) f.b)
    (inner : |s-α| < |ψ y-α|) (t : ℝ) : (f.data l).vel zero_lt_one (s,t)=0 := by
  let I := around (ψ y) f.b ∩ {s : ℝ | |s-α| < |ψ y-α|}
  have oi : IsOpen I := isOpen_Ioo.inter (isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const)
  obtain ⟨ct,_,_,_,_⟩ := f.charts l hl
  apply zero_velocity_of_zero_traces _ oi _ s ⟨hs,inner⟩ t
  intro w hw θ
  let q := (w,θ)
  have reg := (ct.regular q hw.1).self_of_nhds
  have cut := covered _ reg.mem (by rw [ct.flux q hw.1]; exact hw.2)
  have pz : act (K a o) p (ct.x q)=0 := by
    change fderiv ℝ p (ct.x q) (K a o (ct.x q))=0
    rw [reg.dp,ContinuousLinearMap.smul_apply]
    change _ * act (K a o) ψ (ct.x q)=0
    rw [cut.2,mul_zero]
  have uz : corrected (K a o) B p (ct.x q)=0 := by
    simp only [corrected,cut.1,pz,zero_div,zero_smul,add_zero]
  have ss := (ct.raw_and_s isOpen_Ioo dom eq qs hw.1 θ).2
  refine ⟨(ct.deltaTrace q hw.1).trans cut.2,?_,?_,?_⟩
  · change (f.data l).s q=0
    change (f.data l).s q=2*(B (ct.x q) ⬝ᵥ corrected (K a o) B p (ct.x q)) at ss
    rw [ss,uz,dotProduct_zero,mul_zero]
  · rw [ct.innerTrace q hw.1,uz,zero_dotProduct]
  · rw [ct.transverseTrace q hw.1]
    simp only [act,uz,map_zero,zero_div]

#print axioms zero_velocity_of_zero_traces
#print axioms physical_velocity_known
end QSR.FrontVelocity
