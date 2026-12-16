import Finite2h
import PlaceC2h
import PlaceH2h
import DiffC2h
import DiffH2h
import DiffVelocity2h
import Special2h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 90000000
set_option maxRecDepth 85000

noncomputable def Branch2h {F : Type} [Field F] [Algebra ℂ F] (p t m e : F) : Prop :=
  Transcendental ℂ p ∧ IsAlgebraic (IntermediateField.adjoin ℂ ({p} : Set F)) t ∧
  t≠0 ∧ t+(p+2)^2≠0 ∧ C2h p t≠0 ∧ H2h p t≠0 ∧
  den2h p t m≠0 ∧ e = -free2h p t m/den2h p t m ∧
  quartic2h p t m=0 ∧ obs2h p t m e=0 ∧ first2h p t m e=0 ∧ second2h p t m e=0

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m₀ : Mark Ω B Ψ}
variable {h : Ready u m₀} {O : ValuationSubring K} {η : K}
variable {p m t e : ResidueField O}

theorem branch2h (co : ConstantsIn O) (g : Tangent69 h O η)
    (hp : Pair74 h O η 1 p (t-p^2-2*p))
    (ht : Pair74 h O η 1 t (dt2h p t m e))
    (hm : Pair74 h O η 1 m ((2-p-m)*m+2*p*e)) (he : Pair74 h O η 1 e (e*(2-m)))
    (f : obs2h p t m e=0) (nq : t-p^2-2*p≠0) (ne : 2*e≠m) :
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    Branch2h p t m e := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have tr := transcendentalW2c co g hp nq
  have d := nextobs2h co g hp ht hm he f
  have dd := nextfirst2h co g hp ht hm he d
  have alg : IsAlgebraic (IntermediateField.adjoin ℂ ({p} : Set (ResidueField O))) t := by
    by_contra z
    apply dependence2h f d dd
    apply Fiber.join_pair tr (show Transcendental (IntermediateField.adjoin ℂ
      ({p} : Set (ResidueField O))) t from z)
    exact ⟨⟨p,IntermediateField.mem_adjoin_simple_self ℂ p⟩,rfl⟩
  obtain ⟨nt,nt'⟩ := special2h co g hp ht f nq ne
  have nc : C2h p t≠0 := by
    intro a
    have x := nextC2h co g hp ht hm he a
    exact rejectC2h tr f a x (nextCd2h co g hp ht hm he x)
  have nh : H2h p t≠0 := by
    intro a
    have x := nextH2h co g hp ht hm he a
    exact rejectH2h tr f a x (nextHd2h co g hp ht hm he x)
  have den := den_ne2h f nh
  refine ⟨tr,alg,nt,nt',nc,nh,den,?_,quartic_eq2h f d,f,d,dd⟩
  apply (eq_div_iff den).mpr
  linear_combination clear2h f

theorem actual_branch2h (co : ConstantsIn O) (g : Tangent69 h O η)
    {q Q b M : ResidueField O}
    (hp : Pair74 h O η 1 p q) (hq : Pair74 h O η 1 q Q)
    (hm : Pair74 h O η 1 m M) (hb : Pair74 h O η 1 b (b*(2-m)))
    (md : eqM2g p m b M=0) (flow : eqQ2g p m b q Q=0) (obs : eqB2g p m b q=0)
    (nq : q≠0) (ne : b≠4*m) :
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    Branch2h p (q+p^2+2*p) m (b/8) := by
  letI : CharZero (ResidueField O) := co.characteristic
  let e := b/8
  let t := q+p^2+2*p
  have h0 : Pair74 h O η 1 p (t-p^2-2*p) := by
    convert hp using 1
    unfold t
    ring
  have h1 : Pair74 h O η 1 t (dt2h p t m e) := by
    have r := (hq.add (hp.times hp)).add (hp.num 2)
    simp only [Nat.cast_ofNat] at r
    unfold dt2h t e
    unfold eqQ2g at flow
    convert r using 1
    · ring
    · linear_combination -flow/4
  have h2 : Pair74 h O η 1 m ((2-p-m)*m+2*p*e) := by
    convert hm using 1
    unfold e
    unfold eqM2g at md
    linear_combination -md/4
  have h3 : Pair74 h O η 1 e (e*(2-m)) := by
    have k := Pair74.cst (h:=h) (η:=η) co (1/8)
    rw [map_div₀,map_one,map_ofNat] at k
    convert k.times hb using 1 <;> unfold e <;> ring
  apply branch2h co g h0 h1 h2 h3
  · unfold obs2h t e
    unfold eqB2g at obs
    linear_combination obs/8
  · unfold t
    convert nq using 1
    ring
  · unfold e
    intro z
    apply ne
    linear_combination 4*z

end QSR.Integration.Ord.AxisField.Lower
