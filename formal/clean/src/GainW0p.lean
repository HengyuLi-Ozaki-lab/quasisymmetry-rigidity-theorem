import GainW0o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {e : K}

theorem deltaW0p (g : MovingW0j h O e 1) {z : K} (mz : z∈intrinsic h)
    (iz : z/e∈O) : δ z∈O := by
  have i := scaledN1q g g.me g.ne (ratesN1q g).1 mz (Reduces.self (⟨_,iz⟩:O))
  rw [mul_div_cancel_left₀ _ g.ne] at i
  exact as_member i

theorem gainW0p (g : MovingW0j h O e 1) {z : K} (mz : z∈intrinsic h)
    (f : (e^2*δ (δ z)+2*(e*δ z)+2*z)/e∈O) : z/e∈O := by
  by_contra bad
  have ne := g.ne
  have nz : z≠0 := by intro p;rw [p,zero_div] at bad;exact bad O.zero_mem
  obtain ⟨c,t,_,s⟩ := pole_inverse bad
  have se : Reduces O (e/z) 0 := by rw [←inv_div];exact ⟨c,eq_inv_of_mul_eq_one_left t,s⟩
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  obtain ⟨y,dy⟩ : ∃ y, Reduces O (e*δ z/z) y := ⟨_,Reduces.self (⟨_,g.log _ mz⟩:O)⟩
  have unit : Reduces O (z⁻¹*z) 1 := by rw [inv_mul_cancel₀ nz];exact Reduces.one O
  obtain ⟨p,q⟩ := jet2W1i h g.still g.me ne (inv_mem mz) (inv_ne_zero nz) mz
    g.de (logInvW1jS nz dy) unit
  have r : Reduces O (e/z*((e^2*δ (δ z)+2*(e*δ z)+2*z)/e)) ((y+1)*(y+2)) := by
    convert (q.add (two.mul p)).add (two.mul unit) using 1
    · field_simp
      ring
    · ring
  rcases mul_eq_zero.mp (r.unique (smulW1f se f)) with a | b
  · rw [eq_neg_of_add_eq_zero_left a] at dy
    exact bad (rateN1q g g.me ne mz (ratesN1q g).1 dy)
  · rw [eq_neg_of_add_eq_zero_left b] at dy
    have v := rateN1q g (pow_mem g.me 2) (pow_ne_zero 2 ne) mz (ratesN1q g).2 dy
    apply bad
    convert O.toSubring.mul_mem v (as_member g.te) using 1
    field_simp <;> ring

end QSR.Integration.Ord.AxisField.Lower
