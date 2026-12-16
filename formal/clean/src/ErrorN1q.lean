import NormN1q
import ClockN1q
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

theorem errorFormN1q (r : Remaining) (rows : FieldRows h r) (g : MovingW0j h O e 1)
    (mv : V76 h∈O) (sb : Reduces O (bendN1q h e) 0) :
    let b := bendN1q h e
    let x := corrN1q h e
    ∃ C∈O, e*δ (b+8*x)+2*(b+8*x)+4*b*x+24*x^2+
      e*W h*(4*x-8*(e*δ x)-16*x^2+6*b)=e^2*C := by
  intro b x
  have co := g.co
  letI : CharZero (ResidueField O) := co.characteristic
  have re (z : ℝ) : realInclusion z∈O := co (z:ℂ)
  have cq : q68 h∈O := O.toSubring.mul_mem (re m.a) (re m.b)
  have j : e^2*k h^2∈O := by
    have l := O.toSubring.sub_mem (as_member sb) (natCast_mem O.toSubring 4)
    rw [bendN1q,Nat.cast_ofNat,add_sub_cancel_right] at l
    exact l
  have ex : e*X h∈O := by rw [g.one];exact O.one_mem
  have md := (xjetsW1i h g.still g.me g.ne g.one g.de).1
  have v : Reduces O (V76 h) (residue O ⟨_,mv⟩) := Reduces.self (⟨_,mv⟩:O)
  obtain ⟨p,q⟩ := jet2W1i h g.still g.me g.ne (one_mem (intrinsic h)) one_ne_zero
    vmemW1i g.de (y:=0) (w:=residue O ⟨_,mv⟩) (by simp only [show δ (1:K)=0 by simpa using derivative_numeral δ 1,mul_zero,zero_div,neg_zero]; exact Reduces.zero O)
    (by rw [one_mul];exact v)
  rw [one_mul] at p q
  have err := memN1q (re m.a) cq (re m.lam) g.iw (re r.K₀) (re (r.p₂ 0)) (re (r.p₂ 1))
    (re (r.p₂ 2)) (as_member g.st) mv (as_member g.te) j ex (as_member md) (as_member p) (as_member q)
  let a := realInclusion m.a
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have nu := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have na : a≠0 := (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have un := (two.mul ((co.specialize (m.a:ℂ)).pow 2))
  have inv := (Reduces.one O).div un (mul_ne_zero two_ne_zero (pow_ne_zero 2 nu))
  refine ⟨_,O.toSubring.mul_mem (O.toSubring.neg_mem err) (as_member inv),?_⟩
  have van := normN1q a (q68 h) (realInclusion m.lam) (W h) (realInclusion r.K₀)
    (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    (k h) (k h)⁻¹ (X h) (δ (X h)) (δ (δ (X h))) (V76 h) (δ (V76 h)) (δ (δ (V76 h))) e g.one
  dsimp only [a] at van
  rw [exactW1i h r rows,mul_zero] at van
  have d8 : δ (8:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (8:ℂ)
  have d : e*δ (b+8*x)=(8-2*b)*x+8*(e*δ x) := by
    rw [map_add,Derivation.leibniz,d8,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,mul_add]
    rw [show e*δ b=(8-2*b)*x from (clockN1q g).1]
    ring
  rw [d,show e*δ x=_ from (clockN1q g).2]
  dsimp only [b,x,bendN1q,corrN1q]
  change realInclusion m.a≠0 at na
  change _ = e^2 * (-_ * (1/(2*(realInclusion m.a)^2)))
  field_simp
  simp only [one_div]
  linear_combination -van

end QSR.Integration.Ord.AxisField.Lower
