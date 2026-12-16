import WaveAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}


variable {x₀ : K} {u₀ u₁ : ResidueField O}

theorem trim (nr : r≠0) (rr : Reduces O r 0) (ne : η≠0) (sm : Reduces O (η/r) 0)
    (hz : Reduces O z n) (hx : Reduces O ((x-px z r)/η) A)
    (hy : Reduces O ((y-py z r)/η) U) :
    Wave O r (x-2) (-2) (-2) (-6*n) ∧ Wave O r y 0 0 (-12*n) := by
  have clip {u : K} {c : ResidueField O} (hc : Reduces O (u/η) c) :
      Reduces O (u/r) 0 := by
    have h := hc.mul sm
    rwa [div_mul_div_cancel₀ ne,mul_zero] at h
  have two : Reduces O 2 2 := by simpa using num O 2
  have a := (clip hx).add ((((num O 6).neg.mul hz)).add (((num O 24).mul hz).mul rr))
  have b := (clip hy).add ((((num O 12).neg.mul hz)).sub
    ((((num O 24).mul hz).mul (hz.sub two)).mul rr))
  refine ⟨Wave.make rr nr two.neg ?_, Wave.make rr nr (Reduces.zero O) ?_⟩
  · convert a using 1
    · unfold px
      field_simp
      ring
    · push_cast; ring
  · convert b using 1
    · unfold py
      field_simp
      ring
    · push_cast; ring

theorem flow (co : ConstantsIn O) (nr : r≠0) (rr : Reduces O r 0)
    (ne : η≠0) (sm : Reduces O (η/r) 0) (hz : Reduces O z n) (nn : n≠0)
    (rp : Reduces O (x-2) (-2)) (sx : Reduces O x 0)
    (dd : η*δ (4*z^2*r)=(2-z)*(4*z^2*r+4*z)-4*(η*δ z))
    (hm : Reduces O (eqM2g (x-2) z (4*z^2*r+4*z) (η*δ z)/η) M) :
    Wave O r (η*δ z) (z*(2-z)) (n*(2-n)) (-2*n^2) ∧
    Reduces O ((η*δ r)/r) n := by
  have sc := hm.mul sm
  rw [div_mul_div_cancel₀ ne,mul_zero,div_eq_inv_mul] at sc
  obtain ⟨p,q⟩ := ShiftedAH.reduce co hz nn rr dd sc
  rw [←div_eq_inv_mul,zero_div] at p
  rw [←div_eq_inv_mul,neg_zero,zero_div] at q
  have two : Reduces O 2 2 := by simpa using num O 2
  have a := p.add ((hz.mul rp).mul hz)
  have b := q.add ((hz.sub sx).sub ((((two.mul hz).mul rp).mul rr)))
  refine ⟨Wave.make rr nr (hz.mul (two.sub hz)) ?_,?_⟩
  · convert a using 1
    · unfold gz
      field_simp
      ring
    · ring
  · convert b using 1
    · unfold gr
      field_simp
      ring
    · ring

end QSR.Integration.Ord.AxisField.Lower.MixedAK
