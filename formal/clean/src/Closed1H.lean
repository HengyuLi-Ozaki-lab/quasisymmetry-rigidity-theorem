import Necessary1H
import Forbid1H
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1

variable {r : Remaining} {T : ℂ} {w : ResidueField O}

theorem collision (s : Setup h O r T w) : False := by
  let ι := putConstant s.co
  let j := algebraMap ℂ K
  let a : ℂ := m.a
  let b : ℂ := m.b
  let l : ℂ := m.lam
  let c := cst m
  let d := moment m r
  let n := offset m r
  let v := W h*δ (torque h)
  let U := j c*torque h+v
  let P := firstBlock a b c l d T
  let L := rowL a c l d (c*T)
  let R := gradB a c l d (c*T)
  let S := gradC c l d (c*T)
  let H := h0 a b l T
  let I := h1 a T
  have qt : Stage h O (-W h) (j c) (W h^2) (v^2) (rowL (j a) (j c) (j l) (j d) U*v)
      (rowB (j a) (j c) (j l) (j d) (j n) U) (rowC (j c) (j l) (j d) (j n) U)
      (ι c) (w^2) (ι H+ι I*w^2) (ι L) (ι R) (ι S) := by
    let k := Lift.cst h s.co (-W h)
    have pv := velE s.jw s.jf
    have pu := auxE (Lift.cst h s.co 1 c) s.jw s.jt s.jf
    have k0 := componentZero s.co s.test
    refine ⟨k c,⟨_,quadE s.jw⟩,vec0 pv,?_,?_,?_⟩
    · have y := vec1 s.co (k a) (k c) (k l) (k d) pu pv
      simpa only [H,I,L,mapH0,mapH1,rowL,map_mul,map_add,map_pow,map_ofNat,map_neg,map_sub,
        neg_mul] using y
    · have y := vec2 s.co (k a) (k c) (k l) (k d) (k n) pu k0.1
      simpa only [H,I,R,mapH0,mapH1,gradB,map_mul,map_add,map_pow,map_ofNat,map_neg,map_sub,
        neg_mul] using y
    · have y := vec3 s.co (k c) (k l) (k d) (k n) pu k0.2
      simpa only [H,I,S,mapH0,mapH1,gradC,map_mul,map_add,map_pow,map_ofNat,map_neg,map_sub,
        neg_mul] using y
  have clock : Pair74 h O (-W h) 1 (w^2) (2*w^2*(w^2+ι c)) := by
    convert scaleD s.rw.neg (square (pair h (inW h) s.rw s.dw)) using 1
    ring
  have rate : Reduces O (2*(-W h)*X h) (-(2*w^2)) := by
    have e := ((num O 2).mul s.rw.neg).mul s.rx
    simp only [Nat.cast_ofNat] at e
    convert e using 1
    ring
  apply reject a b c l d T (na m) (nb m) (nc m) rfl s.test.balance
  refine necessary s.co c L R S H I P rfl s.tr qt (scaleLog s.tang.2.2.1 s.rw.neg) rate clock ?_
  rw [show P=firstBlock a b c l d T from rfl,mapFirst]
  exact s.initial

theorem noMatch (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (prev : EndsW1o h) (base : ∀ z∈FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (g : TangentT1 h O) (v : Matched h O r T) : False := by
  obtain ⟨w,s⟩ := setup r rows tw prev base st g v
  exact collision s

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
