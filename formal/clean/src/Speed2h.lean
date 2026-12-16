import Branch2h
import Moving2h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 95000000
set_option maxRecDepth 85000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m₀ : Mark Ω B Ψ}
variable {h : Ready u m₀} {O : ValuationSubring K} {η : K}
variable {p m : ResidueField O}

theorem screen2h (co : ConstantsIn O) (g : Tangent69 h O η)
    {q Q b M : ResidueField O}
    (hp : Pair74 h O η 1 p q) (hq : Pair74 h O η 1 q Q)
    (hm : Pair74 h O η 1 m M) (hb : Pair74 h O η 1 b (b*(2-m)))
    (md : eqM2g p m b M=0) (flow : eqQ2g p m b q Q=0) (obs : eqB2g p m b q=0)
    (nq : q≠0) (ne : b≠4*m) :
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    let t := q+p^2+2*p
    Transcendental ℂ t ∧ Pair74 h O η 1 t (dt2h p t m (b/8)) ∧
      dt2h p t m (b/8)≠0 ∧ Branch2h p t m (b/8) := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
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
  have branch := actual_branch2h co g hp hq hm hb md flow obs nq ne
  have nt : t≠0 := branch.2.2.1
  have f : obs2h p t m e=0 := by
    unfold obs2h t e
    unfold eqB2g at obs
    linear_combination obs/8
  have mv := moving_speed2h co g h0 h1 h2 h3 f nt (by unfold t; convert nq using 1; ring)
  exact ⟨transcendentalW2c co g h1 mv,h1,mv,branch⟩

end QSR.Integration.Ord.AxisField.Lower
