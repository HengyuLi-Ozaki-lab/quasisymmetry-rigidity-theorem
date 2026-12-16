import Coords74
import Check74
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {w v x : ResidueField O} (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (η*X h) x) (hy : Reduces O (η*y68 h) 0)
    (hd : Reduces O (η^2*δ (X h)) (4*x^2)) (he : Reduces O (η^2*δ (y68 h)) 0)
    {l : K} {u₀ f : ResidueField O}
    (ra : Reduces O (η/l) u₀) (rb : Reduces O ((k h)⁻¹/l) f)

include co st g hw hu in
theorem p74 (rows : FieldRows h r)
    (sm : Reduces O ((k h)⁻¹^2/η) 0) (s4 : Reduces O ((k h)⁻¹^4/η^3) 0) :
    Reduces O (η * read55 h r rp74) 0 := by
  have z := low74 h r co (slots70 h r co st g (as_member hw) (as_member hu)) 4 η _ rowP74 (by
    intro d i e v m
    simp only [weight74,if_true,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at e
    exact gapP74 st g.tiny g.ne sm s4 e.1 e.2.1 e.2.2 m)
  have hp : read55 h r originalP59 = 0 := rowP_zero h r rows
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  change Reduces O ((k h)⁻¹^4 * η *
    (2*(realInclusion m.a)^3*read55 h r originalP59 - (k h)^4*read55 h r rp74)) 0 at z
  rw [hp,mul_zero,zero_sub,mul_neg,show (k h)⁻¹^4 * η * ((k h)^4*read55 h r rp74) =
    ((k h)⁻¹*k h)^4 * (η*read55 h r rp74) by ring,inv_mul_cancel₀ nk,one_pow,one_mul] at z
  simpa only [neg_neg,neg_zero] using z.neg

include co st g hw hu hx ra in
theorem Jrate74 (rows : FieldRows h r)
    (sm : Reduces O ((k h)⁻¹^2/η) 0) (s4 : Reduces O ((k h)⁻¹^4/η^3) 0)
    {s z : ResidueField O} (hs : Reduces O (S74 h) s) (ns : s ≠ 0)
    (ds : Reduces O (η*δ (S74 h)) (-2*x*s)) (sj : Reduces O (η*J74 h) 0)
    (zj : Reduces O ((η/l)^4 * J74 h) z) :
    Reduces O ((η/l)^4*η*δ (J74 h)) (-(u₀^4*s*w*x)/2) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have r2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have r3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have r4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have r8 : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have r10 : Reduces O 10 10 := by simpa only [map_ofNat] using co.specialize (10:ℂ)
  have c : Reduces O (q68 h) _ := (co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ))
  have first := (g.tiny.mul ((c.neg.sub (r3.mul hs)).add (r2.mul (hw.pow 2)))).sub
    ((r2.mul hw).mul hx)
  have q := (((ra.pow 4).mul (hs.pow 2)).neg.mul first).sub (r4.mul (zj.mul ds))
  have side := ((((r10.mul hw).mul hs).mul zj).mul g.tiny).sub (((r8.mul hx).mul hs).mul zj)
  have full := (q.add side).add ((r8.mul sj).mul zj)
  have orig := (ra.pow 4).mul (p74 h r co st g hw hu rows sm s4)
  rw [readP74] at orig
  have rez := (orig.sub full).div (r4.mul hs) (mul_ne_zero (by norm_num) ns)
  have nz := hs.nonzero ns
  have four : (4:K) ≠ 0 := r4.nonzero (by norm_num)
  convert rez using 1
  · apply (eq_div_iff (mul_ne_zero four nz)).mpr
    ring
  · apply (eq_div_iff (mul_ne_zero (by norm_num) ns)).mpr
    ring

end QSR.Integration.Ord.AxisField.Lower
