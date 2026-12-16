import QSR.Release2.front_coupling.marked_speed

/-! Injectivity on an entire half-open angular turn, using the actual meridional slices. -/
noncomputable section
namespace QSR.FrontMark
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport QSR.TokamakTaylor
open Set Filter Matrix Metric Function
open scoped ContDiff Topology
open private double_cross from QSR.Release2.front_coupling.marked_period
open private rotate_deriv rotate_zero from QSR.Release2.front_coupling.marked_rotation

private theorem compose_turn (a : V) (s t : ℝ) (v : V) :
    tokamakTurn a s (tokamakTurn a t v)=tokamakTurn a (s+t) v := by
  rw [tokamakTurn_add]; rfl

private theorem meridional_signal {a k v : V} (an : a≠0) (orth : k ⬝ᵥ a=0) (plane : k ⬝ᵥ v=0) (t : ℝ) :
    let c := Real.sqrt (a ⬝ᵥ a)
    k ⬝ᵥ tokamakTurn a t v=Real.sin (c*t)*(c⁻¹*(k ⬝ᵥ (a ×₃ v))) ∧
    k ⬝ᵥ (a ×₃ tokamakTurn a t v)=Real.cos (c*t)*(k ⬝ᵥ (a ×₃ v)) := by
  rw [turn_rodrigues a v an]
  constructor
  · simp [dotProduct_add,dotProduct_sub,dotProduct_smul,orth,plane,smul_eq_mul]
  · simp [map_add,map_sub,LinearMap.map_smul,double_cross,dotProduct_add,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,orth,plane]

/-- Two vectors in the same oriented open meridional half-plane can have the
same rotated image only at equal angles on one half-open turn. -/
theorem oriented_half_turn_injective {a k v w : V} (an : a≠0) (orth : k ⬝ᵥ a=0)
    (planeV : k ⬝ᵥ v=0) (planeW : k ⬝ᵥ w=0)
    (posV : 0<k ⬝ᵥ (a ×₃ v)) (posW : 0<k ⬝ᵥ (a ×₃ w)) {s t : ℝ}
    (short : |s-t|<2*Real.pi/Real.sqrt (a ⬝ᵥ a))
    (same : tokamakTurn a s v=tokamakTurn a t w) : s=t := by
  let c := Real.sqrt (a ⬝ᵥ a)
  have ap : 0<a ⬝ᵥ a := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (a i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr an))
  have cp : 0<c := Real.sqrt_pos.mpr ap
  have tr : v=tokamakTurn a (t-s) w := by
    have e := congrArg (tokamakTurn a (-s)) same
    rwa [compose_turn,compose_turn,neg_add_cancel,tokamakTurn_zero,ContinuousLinearMap.one_apply,←sub_eq_neg_add] at e
  obtain ⟨ang,side⟩ := meridional_signal an orth planeW (t-s)
  change k ⬝ᵥ tokamakTurn a (t-s) w=Real.sin (c*(t-s))*(c⁻¹*(k ⬝ᵥ (a ×₃ w))) at ang
  change k ⬝ᵥ (a ×₃ tokamakTurn a (t-s) w)=Real.cos (c*(t-s))*(k ⬝ᵥ (a ×₃ w)) at side
  rw [←tr,planeV] at ang
  rw [←tr] at side
  have sn := (mul_eq_zero.mp ang.symm).resolve_right (mul_ne_zero (inv_ne_zero cp.ne') posW.ne')
  have co : 0<Real.cos (c*(t-s)) := pos_of_mul_pos_left (side ▸ posV) posW.le
  have one : Real.cos (c*(t-s))=1 := by
    have sq := Real.sin_sq_add_cos_sq (c*(t-s))
    rw [sn] at sq; nlinarith
  have lim : |c*(t-s)|<2*Real.pi := by
    rw [abs_mul,abs_of_pos cp,abs_sub_comm,mul_comm]
    exact (lt_div_iff₀ cp).mp short
  have eqn := (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.mp lim).1 (abs_lt.mp lim).2).mp one
  exact sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left cp.ne') |>.symm

/-- Select the same side of every rotating meridional plane on a uniform
label disk and deduce actual Cartesian injectivity on the entire half-open box. -/
theorem marked_half_open_injective {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {a o : V} (ax : a≠0) {α : ℝ} (axisValue : ∀ x∈closure Ω, grad ψ x=0 → ψ x=α)
    {y : V} (iy : y∈Ω) (pos : 0 < |ψ y-α|) (changes : alongB B y≠0) (pure : B y ⬝ᵥ u y=0)
    (covered : ∀ x∈Ω, |ψ x-α| < |ψ y-α| → variation (K a o) B x=0 ∧ act (K a o) ψ x=0)
    {I : Set ℝ} (oi : IsOpen I) {r : ℝ} (rp : 0<r) {P : Cyl→V} (ps : ContDiffOn ℝ ∞ P (I ×ˢ ball 0 r))
    (mid : ∀ t∈I, P (t,0)=rotate a o t y)
    (lab : ∀ q∈I ×ˢ ball 0 r, (ψ (P q)-ψ y,totalPressure p B (P q)-totalPressure p B y)=q.2)
    (slice : ∀ q∈I ×ˢ ball 0 r, ∃ z : ℝ×ℝ, P q=physicalSlice B ψ (fun t => rotate a o t y) (q.1,z))
    {J : Set ℝ} (compact : IsCompact J) (inc : J⊆I) :
    ∃ r'>0, ball (0:ℝ×ℝ) r'⊆ball 0 r ∧ ∀ q∈J ×ˢ ball 0 r', ∀ z∈J ×ˢ ball 0 r',
      |q.1-z.1|<2*Real.pi/Real.sqrt (a ⬝ᵥ a) → P q=P z → q=z := by
  let k := K a o y
  let X := fun q : Cyl => tokamakTurn a (-q.1) (P q-o)
  let S := fun q : Cyl => k ⬝ᵥ (a ×₃ X q)
  let U := I ×ˢ ball (0:ℝ×ℝ) r
  have op : IsOpen U := oi.prod isOpen_ball
  obtain ⟨_,cn,dc⟩ := marked_generator_factor dom eq qs ax axisValue iy pos changes covered
  have ratio : k=generatorMultiple a o u y • u y := by
    simpa [k,rotate_zero] using (rotate_deriv a o y 0).unique (dc 0).2.2
  have n : grad ψ y≠0 := fun z => (sub_ne_zero.mp (abs_pos.mp pos)) (axisValue _ (subset_closure iy) z)
  have un : u y≠0 := fun e => n (by rw [←qs.crossEq _ iy,e,map_zero])
  have kn : k≠0 := ratio ▸ smul_ne_zero (by simpa [rotate_zero] using cn 0) un
  have orth : k ⬝ᵥ a=0 := by rw [dotProduct_comm]; exact dot_self_cross .. 
  have perpendicular : k ⬝ᵥ (y-o)=0 := by rw [dotProduct_comm]; exact dot_cross_self .. 
  have kb : k ⬝ᵥ B y=0 := by rw [ratio,smul_dotProduct,dotProduct_comm (u y),pure,smul_zero]
  have km : k ⬝ᵥ grad ψ y=0 := by rw [ratio,smul_dotProduct,←qs.crossEq _ iy,dot_cross_self,smul_zero]
  have plane (q : Cyl) (hq : q∈U) : k ⬝ᵥ X q=0 := by
    obtain ⟨z,form⟩ := slice q hq
    have dat := front_rotation_data dom eq qs axisValue iy pos covered q.1
    have physical : P q-o=tokamakTurn a q.1 ((y-o)+(z.1 • grad ψ y+z.2 • B y)) := by
      rw [form]
      change rotate a o q.1 y+(z.1 • grad ψ (rotate a o q.1 y)+z.2 • B (rotate a o q.1 y))-o=_
      rw [dat.2.2.1,dat.2.2.2.1]
      simp only [rotate,map_add,map_smul]
      abel
    simp only [X,physical,compose_turn,neg_add_cancel,tokamakTurn_zero,ContinuousLinearMap.one_apply,
      dotProduct_add,dotProduct_smul,perpendicular,km,kb,smul_zero,zero_add]
  have base (t : ℝ) (ht : t∈I) : X (t,0)=y-o := by
    rw [show X (t,0)=tokamakTurn a (-t) (P (t,0)-o) from rfl,mid t ht]
    simp [rotate,compose_turn]
  have sp (q : Cyl) (hq : q∈U) : ContinuousAt S q := by
    have xq : ContDiffAt ℝ ∞ X q := ((tokamakTurn_smooth a).contDiffAt.comp q contDiffAt_fst.neg).clm_apply
      ((ps.contDiffAt (op.mem_nhds hq)).sub contDiffAt_const)
    exact ((dotCLM k).contDiff.contDiffAt.comp q ((crossCLM a).contDiff.contDiffAt.comp q xq)).continuousAt
  let W := {q∈U | 0<S q}
  have wo : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr; rintro q ⟨hq,hp⟩
    exact inter_mem (op.mem_nhds hq) ((sp q hq).eventually (Ioi_mem_nhds hp))
  have cen : J ×ˢ ({0}:Set (ℝ×ℝ))⊆W := by
    rintro ⟨t,w⟩ ⟨ht,rfl⟩
    refine ⟨⟨inc ht,mem_ball_self rp⟩,?_⟩
    change 0<k ⬝ᵥ (a ×₃ X (t,0))
    rw [base t (inc ht)]
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (k i))
      (Ne.symm (dotProduct_self_eq_zero.not.mpr kn))
  obtain ⟨D,A,_,oa,jd,za,inside⟩ := generalized_tube_lemma compact isCompact_singleton wo cen
  obtain ⟨ε,ep,ba⟩ := Metric.mem_nhds_iff.mp (oa.mem_nhds (za (mem_singleton _)))
  let r' := min r ε
  have posr : 0<r' := lt_min rp ep
  have small := ball_subset_ball (min_le_left r ε) (x:=(0:ℝ×ℝ))
  have fit : J ×ˢ ball (0:ℝ×ℝ) r'⊆W := (Set.prod_mono jd ((ball_subset_ball (min_le_right r ε)).trans ba)).trans inside
  refine ⟨r',posr,small,?_⟩
  intro q hq z hz lim equal
  have qg := fit hq
  have zg := fit hz
  have rep (v : Cyl) : tokamakTurn a v.1 (X v)=P v-o := by simp [X,compose_turn]
  have e : tokamakTurn a q.1 (X q)=tokamakTurn a z.1 (X z) := by rw [rep,rep,equal]
  have eqangle := oriented_half_turn_injective ax orth (plane q qg.1) (plane z zg.1) qg.2 zg.2 lim e
  have eqobs := (lab q qg.1).symm
  rw [equal,lab z zg.1] at eqobs
  exact Prod.ext eqangle eqobs

#print axioms oriented_half_turn_injective
#print axioms marked_half_open_injective
end QSR.FrontMark
