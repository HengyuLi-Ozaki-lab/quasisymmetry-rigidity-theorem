import Tags1D
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 640000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC

variable {r : Remaining} {w x y d f : ResidueField O}

theorem pair (h : Ready u m) {z : K} (i : z∈intrinsic h)
    (r : Reduces O z x) (s : Reduces O (δ z) d) : Pair74 h O 1 1 x d :=
  ⟨z,i,by rw [one_mul];exact r,by rw [one_mul,one_mul];exact s⟩

theorem nextD (g : TangentT1 h O) {z : K} (i : z∈intrinsic h)
    (r : Reduces O z x) (p : Pair74 h O 1 1 x d) : Reduces O (δ z) d := by
  have b : δ z∈O := (g.2.2.2 z i 1).1 (as_member r)
  have q := Reduces.self (⟨_,b⟩:O)
  rw [←(pair h i r q).uniqueLogW1e g.2.2.1 p]
  exact q

theorem inW (h : Ready u m) : W h∈intrinsic h :=
  (show L h 1 ≤ intrinsic h from layer_le δ _ _ (fun i _ => seeds δ _ _ i)) (first_coords h).2.1

theorem inX (h : Ready u m) : X h∈intrinsic h :=
  (show L h 1 ≤ intrinsic h from layer_le δ _ _ (fun i _ => seeds δ _ _ i)) (first_coords h).2.2.2

theorem clock (co : ConstantsIn O) (prev : EndsW1o h) (base : ∀ z ∈ FW1g h, z∈O)
    (st : Reduces O (k h)⁻¹ 0) (rw : Reduces O (W h) w) :
    Reduces O (δ (W h)) (-(w^2+FaceZ.constant h co)) := by
  obtain ⟨_,_,q,_⟩ := prev.2 O base st
  have b := (q.sub (rw.pow 2)).sub (cp h co)
  rw [add_sub_cancel_right,add_sub_cancel_right] at b
  convert b using 1
  ring

theorem early (r : Remaining) (co : ConstantsIn O) (g : TangentT1 h O)
    (rw : Reduces O (W h) w) (dw : Reduces O (δ (W h)) (-(w^2+FaceZ.constant h co)))
    (e : Reduces O (X h-W h) 0) : Early h O r := by
  letI : CharZero (ResidueField O) := co.characteristic
  let c := FaceZ.constant h co
  have x := e.add rw
  rw [sub_add_cancel,zero_add] at x
  have p := pair h (inW h) rw dw
  have d := nextD g (inX h) x p
  have z : Pair74 h O 1 1 c 0 := Pair74.cst co _
  have v : Pair74 h O 1 1 (-(w^2+c)) (2*w*(w^2+c)) := by
    convert negPair74 ((square p).add z) using 1
    ring
  have d2 := nextD g (intrinsic_stable h _ (inX h)) d v
  have v' : Pair74 h O 1 1 (2*w*(w^2+c)) (-(2*(w^2+c)*(3*w^2+c))) := by
    convert ((int h O 1 2).times p).times ((square p).add z) using 1
    ring
  have d3 := nextD g (intrinsic_stable h _ (intrinsic_stable h _ (inX h))) d2 v'
  have a := (rw.pow 2).add (cp h co)
  have b := (d.add (rw.pow 2)).add (cp h co)
  have f := d2.sub (((num O 2).mul rw).mul a)
  have t := d3.add (((num O 2).mul a).mul (((num O 3).mul (rw.pow 2)).add (cp h co)))
  simp only [Nat.cast_ofNat] at f t
  constructor
  · unfold Small
    rw [readtag6]
    exact e
  · unfold Small
    rw [readtag7]
    convert b using 1
    ring
  · unfold Small
    rw [readtag8]
    convert f using 1
    unfold c
    ring
  · unfold Small
    rw [readtag9]
    convert t using 1
    unfold c
    ring

end QSR.Integration.Ord.AxisField.Lower.Bounded1
