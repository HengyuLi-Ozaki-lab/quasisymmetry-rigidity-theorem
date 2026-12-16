import LayerAD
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
namespace EqualAD
open FaceZ




variable {F : Type} [Field F] [Algebra ℂ F] {V : ValuationSubring F}
    {L : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ t : F}


variable [CharZero F] {a b l p q r k0 k1 k2 k3 k4 k5 k6 w x y t z : F}

theorem pack
    (na : a≠0) (nt : t≠0) (rel : z*t^2=1)
    (dz : D z=2*z*(x-y))
    (init : Leading a b l p q r k0 k1 k2 k3 k4 k5 k6 w x y t (D x) (D y))
    (const : ∀ V : ValuationSubring F, ConstantsIn V →
      a∈V ∧ b∈V ∧ l∈V ∧ p∈V ∧ q∈V ∧ r∈V ∧ k0∈V ∧ k1∈V ∧ k2∈V ∧ k3∈V ∧ k4∈V ∧ k5∈V ∧ k6∈V ∧ (4*a)⁻¹∈V ∧ (-48*a^2)⁻¹∈V) :
    Rows D z w (a*b) x y := by
  obtain ⟨A,B,C⟩ := leadingSplit na nt rel init
  refine ⟨dz,_,_,_,A,B,C,?_⟩
  intro V co mz
  obtain ⟨ma,mb,ml,mp,mq,mr,mk0,mk1,mk2,mk3,mk4,mk5,mk6,mi,mj⟩ := const V co
  refine ⟨V.toSubring.mul_mem mk6 mj,?_,?_⟩
  · intro u mu muw
    have r0 := (V.toSubring.add_mem (V.toSubring.sub_mem (V.toSubring.sub_mem (V.toSubring.sub_mem (V.toSubring.add_mem (V.toSubring.sub_mem (V.toSubring.sub_mem (V.toSubring.add_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.pow_mem ma 2) (V.pow_mem mb 2)) ml) (V.pow_mem mu 2)) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (2:F)∈V from natCast_mem V.toSubring 2) (V.pow_mem ma 2)) mb) mp) (V.pow_mem mu 2))) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (4:F)∈V from natCast_mem V.toSubring 4) (V.pow_mem ma 2)) mb) (V.pow_mem mu 2))) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (4:F)∈V from natCast_mem V.toSubring 4) ma) (V.pow_mem mb 2)) mr) (V.pow_mem mu 2))) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem ma mb) ml) (V.pow_mem muw 2))) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (6:F)∈V from natCast_mem V.toSubring 6) ma) mb) mq) mu) muw)) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (4:F)∈V from natCast_mem V.toSubring 4) ma) mp) (V.pow_mem muw 2))) (V.toSubring.mul_mem (V.toSubring.mul_mem (show (4:F)∈V from natCast_mem V.toSubring 4) ma) (V.pow_mem muw 2))) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (2:F)∈V from natCast_mem V.toSubring 2) mb) mr) (V.pow_mem muw 2)))
    have g := V.toSubring.mul_mem r0 mi
    convert g using 1
    unfold remP
    ring
  intro u mu muw mux muy mud mue
  have q0 := (V.toSubring.add_mem (V.toSubring.add_mem (V.toSubring.add_mem (V.toSubring.add_mem (V.toSubring.add_mem (V.toSubring.add_mem (V.toSubring.add_mem (V.toSubring.sub_mem (V.toSubring.add_mem (V.toSubring.add_mem (V.toSubring.add_mem (V.toSubring.sub_mem (V.toSubring.sub_mem (V.toSubring.add_mem (V.toSubring.add_mem (V.toSubring.sub_mem (V.toSubring.sub_mem (V.toSubring.add_mem (V.toSubring.sub_mem (V.toSubring.add_mem (V.toSubring.add_mem (V.toSubring.sub_mem (V.toSubring.add_mem (V.toSubring.sub_mem (V.toSubring.sub_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.neg_mem (show (48:F)∈V from natCast_mem V.toSubring 48)) (V.pow_mem ma 3)) (V.pow_mem mb 2)) ml) (V.pow_mem mu 2)) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (96:F)∈V from natCast_mem V.toSubring 96) (V.pow_mem ma 3)) mb) mp) (V.pow_mem mu 2))) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (96:F)∈V from natCast_mem V.toSubring 96) (V.pow_mem ma 3)) mb) (V.pow_mem mu 2))) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (192:F)∈V from natCast_mem V.toSubring 192) (V.pow_mem ma 2)) (V.pow_mem mb 2)) mr) (V.pow_mem mu 2))) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (84:F)∈V from natCast_mem V.toSubring 84) (V.pow_mem ma 2)) mb) ml) (V.pow_mem muw 2))) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (144:F)∈V from natCast_mem V.toSubring 144) (V.pow_mem ma 2)) mb) ml) muw) muy)) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (396:F)∈V from natCast_mem V.toSubring 396) (V.pow_mem ma 2)) mb) mq) mu) muw)) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (432:F)∈V from natCast_mem V.toSubring 432) (V.pow_mem ma 2)) mb) mq) mu) muy)) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (336:F)∈V from natCast_mem V.toSubring 336) (V.pow_mem ma 2)) mp) (V.pow_mem muw 2))) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (576:F)∈V from natCast_mem V.toSubring 576) (V.pow_mem ma 2)) mp) muw) muy)) (V.toSubring.mul_mem (V.toSubring.mul_mem (show (576:F)∈V from natCast_mem V.toSubring 576) (V.pow_mem ma 2)) mud)) (V.toSubring.mul_mem (V.toSubring.mul_mem (show (48:F)∈V from natCast_mem V.toSubring 48) (V.pow_mem ma 2)) mue)) (V.toSubring.mul_mem (V.toSubring.mul_mem (show (672:F)∈V from natCast_mem V.toSubring 672) (V.pow_mem ma 2)) (V.pow_mem muw 2))) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (1824:F)∈V from natCast_mem V.toSubring 1824) (V.pow_mem ma 2)) muw) mux)) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (336:F)∈V from natCast_mem V.toSubring 336) (V.pow_mem ma 2)) muw) muy)) (V.toSubring.mul_mem (V.toSubring.mul_mem (show (192:F)∈V from natCast_mem V.toSubring 192) (V.pow_mem ma 2)) (V.pow_mem mux 2))) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (480:F)∈V from natCast_mem V.toSubring 480) (V.pow_mem ma 2)) mux) muy)) (V.toSubring.mul_mem (V.toSubring.mul_mem (show (48:F)∈V from natCast_mem V.toSubring 48) (V.pow_mem ma 2)) (V.pow_mem muy 2))) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (168:F)∈V from natCast_mem V.toSubring 168) ma) mb) mr) (V.pow_mem muw 2))) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem (show (288:F)∈V from natCast_mem V.toSubring 288) ma) mb) mr) muw) muy)) (V.toSubring.mul_mem (V.toSubring.mul_mem mk0 (V.pow_mem mux 2)) mz)) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem mk1 mu) mux) mz)) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem mk2 muw) mux) mz)) (V.toSubring.mul_mem (V.toSubring.mul_mem mk3 (V.pow_mem mu 2)) mz)) (V.toSubring.mul_mem (V.toSubring.mul_mem (V.toSubring.mul_mem mk4 mu) muw) mz)) (V.toSubring.mul_mem (V.toSubring.mul_mem mk5 (V.pow_mem muw 2)) mz))
  have h := V.toSubring.mul_mem q0 mj
  convert h using 1
  unfold remQ
  ring

theorem algebraicPack {a b l p q r k0 k1 k2 k3 k4 k5 k6 : ℂ} (na : a≠0) (nt : t≠0) (rel : z*t^2=1)
    (dz : D z=2*z*(x-y))
    (init : Leading (algebraMap ℂ F a) (algebraMap ℂ F b) (algebraMap ℂ F l) (algebraMap ℂ F p) (algebraMap ℂ F q) (algebraMap ℂ F r) (algebraMap ℂ F k0) (algebraMap ℂ F k1) (algebraMap ℂ F k2) (algebraMap ℂ F k3) (algebraMap ℂ F k4) (algebraMap ℂ F k5) (algebraMap ℂ F k6) w x y t (D x) (D y)) :
    Rows D z w (algebraMap ℂ F (a*b)) x y := by
  rw [map_mul]
  refine pack ((map_ne_zero _).mpr na) nt rel dz init ?_
  intro V co
  refine ⟨co a,co b,co l,co p,co q,co r,co k0,co k1,co k2,co k3,co k4,co k5,co k6,?_,?_⟩
  · simpa only [map_inv₀,map_mul,map_ofNat] using co (4*a)⁻¹
  · have u := co ((-48*a^2:ℂ)⁻¹)
    rw [map_inv₀,map_mul,map_pow,map_neg,map_ofNat] at u
    exact u

end EqualAD
end QSR.Integration.Ord.AxisField.Lower
