import Eval2iD
import Third2iD
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 460000000
set_option maxRecDepth 200000

theorem eval3_2iD {F : Type} [Field F] [CharZero F] (p t m e : F) :
    G3_2i p t m (e-m/2) = 2*third2iD p t m e := by
  unfold G3_2i third2iD
  push_cast
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m₀ : Mark Ω B Ψ}
variable {h : Ready u m₀} {O : ValuationSubring K} {η : K}

theorem actual2iD (co : ConstantsIn O) (g : Tangent69 h O η)
    {p q m b M : ResidueField O}
    (hp : Pair74 h O η 1 p q) (hm : Pair74 h O η 1 m M)
    (hb : Pair74 h O η 1 b (b*(2-m))) (md : eqM2g p m b M=0)
    (ht : Pair74 h O η 1 (q+p^2+2*p) (dt2h p (q+p^2+2*p) m (b/8)))
    (branch : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
              Branch2h p (q+p^2+2*p) m (b/8)) :
    let t := q+p^2+2*p
    let z := b/8-m/2
    G0_2i p t m z=0 ∧ G1_2i p t m z=0 ∧ G2_2i p t m z=0 ∧ G3_2i p t m z=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  intro t z
  let e := b/8
  have h0 : Pair74 h O η 1 p (t-p^2-2*p) := by
    convert hp using 1
    unfold t
    ring
  have h2 : Pair74 h O η 1 m ((2-p-m)*m+2*p*e) := by
    convert hm using 1
    unfold e
    unfold eqM2g at md
    linear_combination -md/4
  have h3 : Pair74 h O η 1 e (e*(2-m)) := by
    have k := Pair74.cst (h:=h) (η:=η) co (1/8)
    rw [map_div₀,map_one,map_ofNat] at k
    convert k.times hb using 1 <;> unfold e <;> ring
  obtain ⟨_,_,_,_,_,_,_,_,_,hobs,hfirst,hsecond⟩ := branch
  have hthird := nextsecond2iD co g h0 ht h2 h3 hsecond
  unfold z t
  rw [eval0_2iD,eval1_2iD,eval2_2iD,eval3_2iD,hobs,hfirst,hsecond,hthird,mul_zero]
  exact ⟨rfl,rfl,rfl,rfl⟩

end QSR.Integration.Ord.AxisField.Lower
