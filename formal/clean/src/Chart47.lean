import Value47
import Radial47

/-! Obtain the first zero of the normalized hidden coordinates directly
from DN. The second normalized velocity is a unit if the scale is small. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 2000000

theorem map_fastPoly {A F : Type} [CommRing A] [CommRing F]
    (φ : A →+* F) (k j dj ia b ε e U V : A) :
    φ (fastPoly k j dj ia b ε e U V) =
      fastPoly (φ k) (φ j) (φ dj) (φ ia) (φ b) (φ ε) (φ e) (φ U) (φ V) := by
  simp only [fastPoly,map_mul,map_add,map_sub,map_ofNat,map_pow]

section General
variable {F : Type} [Field F] {O : ValuationSubring F}

theorem lift_fastPoly {k j dj ia b ε : F} {ia' b' : ResidueField O}
    (hk : Reduces O k 1) (hj : Reduces O j 0) (hd : Reduces O dj 0)
    (hi : Reduces O ia ia') (hb : Reduces O b b') (hε : Reduces O ε 0) (e U V : O) :
    Reduces O (fastPoly k j dj ia b ε e U V)
      (32 * ia'^2 * (residue O e + residue O U)) := by
  obtain ⟨k0,rfl,sk⟩ := hk
  obtain ⟨j0,rfl,sj⟩ := hj
  obtain ⟨d0,rfl,sd⟩ := hd
  obtain ⟨i0,rfl,si⟩ := hi
  obtain ⟨b0,rfl,sb⟩ := hb
  obtain ⟨ε0,rfl,sε⟩ := hε
  refine ⟨fastPoly k0 j0 d0 i0 b0 ε0 e U V,?_,?_⟩
  · exact map_fastPoly O.subtype _ _ _ _ _ _ _ _ _
  · rw [map_fastPoly,sk,sj,sd,si,sb,sε,fast_center]

structure FastChart (O : ValuationSubring F) (u v : F) where
  e : O
  U : O
  V : O
  ne : e ≠ 0
  first : (U : F) = (e : F)*u
  second : (V : F) = (e : F)*v
  chart : e = 1 ∨ residue O e = 0 ∧ (U = 1 ∨ V = 1)

theorem choose_fast_chart (O : ValuationSubring F) (u v : F) :
    Nonempty (FastChart O u v) := by
  by_cases h : u ∈ O ∧ v ∈ O
  · exact ⟨⟨1,⟨u,h.1⟩,⟨v,h.2⟩,one_ne_zero,(one_mul _).symm,(one_mul _).symm,.inl rfl⟩⟩
  obtain ⟨c⟩ := scale_of_pole (not_and_or.mp h)
  exact ⟨⟨c.e,c.s,c.m,c.ne,c.first,c.second,.inr ⟨c.small,c.chart⟩⟩⟩

theorem FastChart.alternatives {u v : F} (c : FastChart O u v) (zero : residue O c.U = 0) :
    residue O c.e = 1 ∨ residue O c.e = 0 ∧ residue O c.V = 1 := by
  rcases c.chart with eq|⟨small,a|b⟩
  · exact .inl (eq ▸ map_one _)
  · rw [a,map_one] at zero
    exact (one_ne_zero zero).elim
  · exact .inr ⟨small, by rw [b,map_one]⟩

end General

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

noncomputable def fastU := ((δ (k h))⁻¹)^2 * δ (δ (k h))
noncomputable def fastV := ((δ (k h))⁻¹)^2 * δ (δ (j h))
noncomputable def fastT := ((δ (k h))⁻¹)^3 * δ (δ (δ (j h)))

include r in
theorem measured_fast_zero (mf : MeasuredFiber h f) {O : ValuationSubring K}
    (place : FastCenter h f O) (c : FastChart O (fastU h) (fastV h)) :
    residue O c.U = 0 := by
  letI : CharZero (ResidueField O) := place.base.characteristic
  have hi := place.base.specialize ((m.a:ℂ)⁻¹)
  rw [map_inv₀] at hi
  have hb := place.base.specialize (m.b:ℂ)
  have m0 := lift_fastPoly place.curv place.shear place.rate hi hb place.small c.e c.U c.V
  change Reduces O (fastPoly (k h) (j h) (δ (j h)) (fr h r).a⁻¹ (fr h r).b
    (δ (k h))⁻¹ c.e c.U c.V) _ at m0
  rw [c.first,c.second,fast_scale] at m0
  have eq : f.s/(δ (k h))^3 =
      fastRhs (k h) (j h) (δ (j h)) (fr h r).a (fr h r).b (δ (k h))⁻¹ (fastU h) (fastV h) :=
    fast_radial h r f place.nonzero mf
  rw [← eq] at m0
  obtain ⟨w,ew,rw0⟩ := place.radial
  have m1 : Reduces O ((c.e:K)*(f.s/(δ (k h))^3)) (residue O c.e * residue O w) :=
    ⟨c.e*w,by rw [← ew];rfl,map_mul _ _ _⟩
  have idn := m0.unique m1
  rw [rw0,mul_add,mul_comm (residue O c.e),add_eq_left] at idn
  have nz : putConstant place.base ((m.a:ℂ)⁻¹) ≠ 0 :=
    (map_ne_zero _).mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr m.a_ne))
  exact (mul_eq_zero.mp idn).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ nz))

end QSR.Integration.Ord.AxisField
