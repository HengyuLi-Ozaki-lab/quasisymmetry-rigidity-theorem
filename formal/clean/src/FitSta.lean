import PrimitiveSta
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa

variable {e c f r v q : K}

theorem fitting (g : ClockW0j h O e 1)
    (iv : v∈O) (ic : c∈O) (ir : r∈O) (if' : f∈O)
    (mc : c∈intrinsic h) (mv : v∈intrinsic h)
    (dc : δ c=0) (de : δ e= -1-e^2*r) (dv : δ v= -v^2-c+e^2*f)
    (sq : Reduces O (2*v^2+c) 0) :
    ∃ j∈O, 2*(2*v^2+c)-4*c*e*v+3*c^2*e^2=e^3*j := by
  let q := 2*v^2+c
  have ie := as_member g.te
  have iq := as_member sq
  have mq : q∈intrinsic h := add_mem (mul_mem (m₂ h 2) (pow_mem mv 2)) mc
  have dq : δ q=4*v*(e^2*f-v^2-c) := by
    simp only [q,pow_two,map_add,Derivation.leibniz,smul_eq_mul,dc,dv,d₂ 2]
    ring
  have i2 := numeral g.co 2
  have i4 := numeral g.co 4
  have me := g.me
  have i1 := prod (prod i4 iv) (dif (dif (prod (pwr (n:=2) ie) if') (pwr (n:=2) iv)) ic)
  obtain ⟨j,ij,hj⟩ := gain g mq sq 0 i1 (by rw [pow_zero,one_mul,dq])
  rw [pow_one] at hj
  let y := q-2*c*e*v
  have sy : Reduces O y 0 := by
    have x := sq.sub (smulW1f g.te (prod (prod i2 ic) iv))
    rw [sub_zero] at x
    convert x using 1
    unfold y q
    ring
  have my : y∈intrinsic h := sub_mem mq (mul_mem (mul_mem (mul_mem (m₂ h 2) mc) me) mv)
  have dy : δ y = 4*v*e^2*f-2*v*q+2*c*e^2*r*v+c*e*(q+c)-2*c*e^3*f := by
    simp only [y,map_sub,dq,dv,dc,de,Derivation.leibniz,smul_eq_mul,d₂ 2]
    unfold q
    ring
  have iY : 4*v*e*f-2*v*j+2*c*e*r*v+c*(q+c)-2*c*e^2*f ∈ O := by
    repeat' first | assumption | apply dif | apply sum | apply prod | apply pwr
  obtain ⟨l,il,hl⟩ := gain g my sy 1 iY (by rw [dy,hj];ring)
  change y=e^2*l at hl
  let z := 2*y+3*c^2*e^2
  have mz : z∈intrinsic h := add_mem (mul_mem (m₂ h 2) my)
    (mul_mem (mul_mem (m₂ h 3) (pow_mem mc 2)) (pow_mem me 2))
  have sz : Reduces O z 0 := by
    have s := smulW1f g.te (prod (prod (numeral g.co 3) (pwr (n:=2) ic)) ie)
    have a := ((num O 2).mul sy).add s
    simp only [Nat.cast_ofNat,mul_zero,add_zero] at a
    convert a using 1
    unfold z
    ring
  have iZ : 8*v*f-4*v*l+4*c*r*v-2*c*j-4*c*e*f-6*c^2*e*r ∈ O := by
    have i8 := numeral g.co 8
    have i6 := numeral g.co 6
    repeat' first | assumption | apply dif | apply sum | apply prod | apply pwr
  have ez : δ z=e^2*(8*v*f-4*v*l+4*c*r*v-2*c*j-4*c*e*f-6*c^2*e*r) := by
    have du : δ (e^2)=2*e*δ e := by rw [pow_two,Derivation.leibniz,smul_eq_mul];ring
    have df : δ (c^2)=0 := by rw [pow_two,Derivation.leibniz,dc,smul_zero,zero_add]
    simp only [z,map_add,Derivation.leibniz,smul_eq_mul,dy,du,df,de,d₂ 2,d₂ 3]
    unfold y at hl
    unfold q at hl hj ⊢
    linear_combination -4*v*hl-2*c*e*hj
  obtain ⟨l',il',eq⟩ := gain g mz sz 2 iZ ez
  refine ⟨l',il',?_⟩
  unfold z y q at eq
  linear_combination eq

end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
