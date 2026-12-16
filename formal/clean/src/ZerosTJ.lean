import LocalTJ
import Residue0ai
import Final0af
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTJ
open FaceZ





open Time0s Time0t EndW0r CommonTB
open CommonTF (Clock eps Local)

variable {χ c p w a b f : ℝ} {i : ℂ}

theorem transcendental (e : ∃ O, JointPoleW0l h O) :
    Transcendental ℂ (k h) := by
  intro a
  obtain ⟨O,co,out,_⟩ := e
  haveI := IntermediateField.isAlgebraic_adjoin_simple a.isIntegral
  have eq := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {k h})
  have mw := IntermediateField.mem_adjoin_simple_self ℂ (k h)
  rw [eq] at mw
  obtain ⟨v,hv⟩ := IntermediateField.mem_bot.mp mw
  exact out (by rw [←hv];exact co v)

theorem squares {F : Type} [Field F] [CharZero F] (φ : ℝ →+* F)
    (s d a t : ℝ) (ns : s≠0) (na : a≠0)
    {y : F} (sy : y^2+φ a^2=0) (sq : (φ d-2*φ s*y)^2=φ t) :
    d=0 ∧ t= -4*s^2*a^2 := by
  have v : (d^2-4*s^2*a^2-t)^2+(4*d*s*a)^2=0 := by
    apply φ.injective
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
    have z : φ d^2-4*φ s^2*φ a^2-φ t=4*φ d*φ s*y := by
      linear_combination sq-4*(φ s)^2*sy
    rw [z]
    linear_combination (4*φ d*φ s)^2*sy
  have a0 : d^2-4*s^2*a^2-t=0 := by
    nlinarith [sq_nonneg (4*d*s*a)]
  have b0 : 4*d*s*a=0 := by nlinarith
  have nd := (mul_eq_zero.mp ((mul_eq_zero.mp b0).resolve_right na)).resolve_right ns
  have e := (mul_eq_zero.mp nd).resolve_left (by norm_num)
  exact ⟨e,by rw [e] at a0;linarith⟩

theorem atZero (r : Remaining) (rows : FieldRows h r)
    (closed : intrinsic h = L h 3) (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (e : ∃ O, JointPoleW0l h O) (g : Global h χ c) (n : χ≠0)
    (u : phase h χ p w a b=realInclusion f) :
    a=χ*c ∧ f= -4*χ^2*m.a^2 := by
  have tk := transcendental e
  obtain ⟨O,co0,out⟩ := place_over_field ℂ
    (show Transcendental ℂ (k h)⁻¹ from fun a => tk (IsAlgebraic.inv_iff.mp a))
  have co : ConstantsIn O := co0
  letI : CharZero (ResidueField O) := co.characteristic
  let φ := (putConstant co).comp Complex.ofRealHom
  have lift (x : ℝ) : Reduces O (realInclusion x) (φ x) := co.specialize (x:ℂ)
  have ik : Reduces O (k h) 0 := (small_iff (inc_ne (curvature_nonzero h))).mpr out
  obtain ⟨_,gen⟩ := generator h closed
  obtain ⟨my,_⟩ := Small0af.finite_zero gen rank r rows co ik
  obtain ⟨y,ry⟩ := EqualAD.datum _ my
  have sy : y^2+φ m.a^2=0 :=
    ((ry.pow 2).add ((lift m.a).pow 2)).unique (Fiber0ah.roots_small gen rank r rows co ik)
  have two : Reduces O 2 2 := EqualAD.numV O 2
  have m0 : Reduces O (U₀ h) 0 := by
    have w := ik.pow 2
    rw [zero_pow (by decide : 2≠0)] at w
    exact w
  have s0 : Reduces O (U₀ h^2) 0 := by
    have w := m0.pow 2
    rw [zero_pow (by decide : 2≠0)] at w
    exact w
  have z : Reduces O (main h χ p a) (φ (χ*c-a)-2*φ χ*y) := by
    have t := s0.add ((lift χ).mul ((lift c).sub (two.mul ry)))
    rw [←g.eqn n] at t
    have l := ((t.add s0).sub ((two.mul (lift p)).mul m0)).sub (lift a)
    convert l using 1
    rw [map_sub,map_mul]
    ring
  have j := ((z.pow 2).add (((lift w).pow 2).mul s0)).add (((two.mul (lift w)).mul (lift b)).mul m0)
  change Reduces O (phase h χ p w a b) _ at j
  rw [u,mul_zero,mul_zero,add_zero,add_zero] at j
  obtain ⟨d,t⟩ := squares φ χ (χ*c-a) m.a f n m.a_ne sy (j.unique (lift f))
  exact ⟨(sub_eq_zero.mp d).symm,t⟩

end CommonTJ
end QSR.Integration.Ord.AxisField.Lower
