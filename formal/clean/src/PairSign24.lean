import PairOffset24

/-! Recover a single sign on the full band. Nonvanishing alone would
not suffice on a disconnected compact set. Here any negative component
would have a point closest to the center level; regularity gives a strictly
closer point in the same open negative region. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FrontCarleman
open QSR.TransverseFlux QSR.TokamakMeridionalObstruction QSR.FluxTransport
open Set Filter Matrix
open scoped ContDiff Topology
set_option maxHeartbeats 1200000

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar} {a o x w : V}
    {α β s R r l ε : ℝ} {q χ : Smooth}

theorem band_positive (ho : Domain Ω) (hf : Flux Ω B p ψ)
    (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ)
    {H : Scalar} (cn : ∀ y ∈ band Ω ψ w r, ContinuousAt H y)
    (nonzero : ∀ y ∈ band Ω ψ w r, H y ≠ 0)
    (center : ∀ y ∈ level Ω ψ w, 0 < H y) : ∀ y ∈ band Ω ψ w r, 0 < H y := by
  let L := band Ω ψ w r
  let D := L ∩ H ⁻¹' Iic 0
  let d := fun y => |ψ y - ψ w|
  have cont : ContinuousOn H L := fun y hy => (cn y hy).continuousWithinAt
  have kd : IsCompact D :=
    prep.compact.of_isClosed_subset
      (cont.preimage_isClosed_of_isClosed prep.compact.isClosed isClosed_Iic) inter_subset_left
  have c : ContinuousOn d D := fun y hy =>
    (((smoothAt_of_near hf.smoothFlux hy.1.1).continuousAt.sub
      continuousAt_const).abs).continuousWithinAt
  intro y hy
  by_contra! low
  obtain ⟨z,hz,minim⟩ := kd.exists_isMinOn ⟨y,hy,low⟩ c
  have le : H z ≤ 0 := hz.2
  have neg := le.lt_of_ne (nonzero z hz.1)
  have pos : 0 < |ψ z - ψ w| := by
    apply abs_pos.mpr
    intro h
    exact (not_lt_of_ge le) (center z ⟨hz.1.1,sub_eq_zero.mp h⟩)
  have touch := tokamak_regular_flux_front_closure ho.isOpen (prep.within hz.1)
    (smoothAt_of_near hf.smoothFlux hz.1.1).continuousAt pos (prep.regular z hz.1)
  have close : ∀ᶠ t in 𝓝 z, H t < 0 :=
    (cn z hz.1).eventually_lt continuousAt_const neg
  obtain ⟨t,⟨it,near⟩,ht⟩ := ((mem_closure_iff_frequently.mp touch).and_eventually close).exists
  have lt : d t < d z := near
  have td : t ∈ D := ⟨⟨subset_closure it,lt.le.trans hz.1.2⟩,ht.le⟩
  exact not_le_of_gt lt (minim td)

theorem j_sign (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (fb : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ) (hR : r < R) :
    ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ ∀ y ∈ band Ω ψ w r, 0 < η * j B p ψ y := by
  let v := orientation ψ w α * β
  have nz : v ≠ 0 := by
    rcases two_signs ψ w α with e | e <;> simp [v,e,fb.transverse]
  obtain ⟨η,sign,pos⟩ : ∃ η : ℝ, (η = 1 ∨ η = -1) ∧ 0 < η * v := by
    rcases lt_or_gt_of_ne nz with h | h
    · exact ⟨-1,.inr rfl,by simpa using h⟩
    · exact ⟨1,.inl rfl,by simpa using h⟩
  refine ⟨η,sign,band_positive ho hq.flux prep (H:=fun y => η * j B p ψ y) ?_ ?_ ?_⟩
  · intro y hy
    exact continuousAt_const.mul
      (j_smooth he hq (prep.within hy) (prep.regular y hy)).continuousAt
  · intro y hy
    exact mul_ne_zero (left_ne_zero_of_mul pos.ne') (fb.j_ne hR hy)
  · intro y hy
    have eq := (fb.center y hy).1
    rw [signed_j] at eq
    have jv : j B p ψ y = v := by
      unfold v
      rw [← eq]
      rcases two_signs ψ w α with h | h <;> simp [h]
    change 0 < η * j B p ψ y
    rw [jv]
    exact pos

theorem k_angle (hq : StrongQS Ω B p ψ u) (ix : x ∈ Ω) (reg : grad ψ x ≠ 0)
    (w : V) (α : ℝ) (a o : V) :
    angularForm u (signedNormal ψ w α) ψ w α x (K a o x) = k u ψ a o x := by
  have z : dualB u ψ x (signedNormal ψ w α x) = 0 := by
    rw [signedNormal,map_smul,(dualB_data hq ix reg).1,smul_zero]
  rw [angularForm,dualAngle,z,zero_smul,sub_zero]
  rfl

theorem pair_sign (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (fb : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ) (hR : r < R)
    (nz : pairing B u w = 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ y ∈ band Ω ψ w r, 0 < σ * (k u ψ a o y / j B p ψ y) := by
  obtain ⟨η,sign,good⟩ := j_sign ho he hq fb prep hR
  refine ⟨s*η,?_,?_⟩
  · rcases fb.sign with f | f <;> rcases sign with h | h <;> simp [f,h]
  intro y hy
  have hg := (fb.laws r hR y hy).2.2.2.2.2.2.2.2.2 nz
  rw [k_angle hq (prep.within hy) (prep.regular y hy)] at hg
  have hp := div_pos (fb.positive.trans hg) (good y hy)
  rcases sign with h | h <;> simp [h,div_eq_mul_inv,mul_assoc] at hp ⊢ <;> exact hp

end QSR.DC.Rate
