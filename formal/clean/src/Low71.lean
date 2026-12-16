import Weight71
import Slots70
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : W h ∈ O) (hu : U h ∈ O)
    {ρ : K} (sr : Reduces O ρ 0) (eq : η = (k h)⁻¹^2 * ρ)

def Budget71 (O : ValuationSubring K) (t ρ : K) (s : Bool) (n j : ℕ) (z : K) :=
  Bound71 O s (t^n * ρ^j * z)

include co st g hw hu sr eq in
theorem budget71 {s : Bool} {n j : ℕ} {t : Term55} (cert : check71 s n j (Pack.runCode t) = true) :
    Budget71 O (k h)⁻¹ ρ s n j (read55 h r t) := by
  letI : CharZero (ResidueField O) := co.characteristic
  let p := Pack.runCode t
  obtain ⟨ok,v⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨ns,_,eqt⟩ := runCode_spec h r t ok
  obtain ⟨val,num,strict⟩ := raw71 st sr eq (slots70 h r co st g hw hu) v
  rw [eqt] at num
  have nat : Reduces O (p.s:K) (p.s:ResidueField O) := by
    simpa only [map_natCast] using co.specialize (p.s:ℂ)
  have a : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have den := nat.mul (a.pow p.d)
  have nz : (p.s:ResidueField O) * (putConstant co (m.a:ℂ))^p.d ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr ns)
      (pow_ne_zero _ ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)))
  have out := num.div den nz
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  change Reduces O (((k h)⁻¹^(n+p.d) * ρ^j * (read55 h r t * (p.s:K) *
      (k h * realInclusion m.a)^p.d)) / ((p.s:K)*(realInclusion m.a)^p.d)) (val / _) at out
  rw [pow_add,mul_pow,show (k h)⁻¹^n * (k h)⁻¹^p.d * ρ^j *
      (read55 h r t * (p.s:K) * (k h ^ p.d * (realInclusion m.a)^p.d)) =
      ((k h)⁻¹^n * ρ^j * read55 h r t) * ((p.s:K)*(realInclusion m.a)^p.d) *
        ((k h)⁻¹^p.d * (k h)^p.d) by ring,
      ← mul_pow,inv_mul_cancel₀ kn,one_pow,mul_one,mul_div_cancel_right₀ _ (den.nonzero nz)] at out
  exact ⟨_,out,fun h => by rw [strict h,zero_div]⟩

variable {t : K} {n j n' j' : ℕ} {a b : K} {s : Bool}
theorem Budget71.mul (ha : Budget71 O t ρ false n j a) (hb : Budget71 O t ρ s n' j' b) :
    Budget71 O t ρ s (n+n') (j+j') (a*b) := by
  obtain ⟨x,x',_⟩ := ha
  obtain ⟨y,y',e⟩ := hb
  refine ⟨x*y,?_,fun h => by rw [e h,mul_zero]⟩
  change Reduces O _ (x*y)
  rw [pow_add,pow_add]
  convert x'.mul y' using 1
  ring

theorem Budget71.strict (ha : Budget71 O t ρ true n j a) :
    Reduces O (t^n * ρ^j * a) 0 := by
  obtain ⟨_,x,e⟩ := ha
  exact e rfl ▸ x
theorem Budget71.cancel (ha : Budget71 O t ρ true n j (a-b)) (z : a = 0) :
    Budget71 O t ρ true n j b := by
  have x := ha.strict.neg
  rw [z,zero_sub,mul_neg,neg_neg,neg_zero] at x
  exact ⟨_,x,fun _ => rfl⟩
theorem Budget71.add (ha : Budget71 O t ρ true n j a) (hb : Budget71 O t ρ true n j b) :
    Budget71 O t ρ true n j (a+b) := by
  have x := ha.strict.add hb.strict
  rw [← mul_add,zero_add] at x
  exact ⟨_,x,fun _ => rfl⟩
theorem Budget71.sub (ha : Budget71 O t ρ true n j a) (hb : Budget71 O t ρ true n j b) :
    Budget71 O t ρ true n j (a-b) := by
  have x := ha.strict.sub hb.strict
  rw [← mul_sub,sub_zero] at x
  exact ⟨_,x,fun _ => rfl⟩

end QSR.Integration.Ord.AxisField.Lower
