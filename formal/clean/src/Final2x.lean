import Solve2x
import Coords2x
import Final2y
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.First2x
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}

open First2y

/-- Remaining degree-two calculation on the actual representatives. Higher
    terms can be absorbed into these six coefficients without changing residues. -/
def Observations (h : Ready u m) (O : ValuationSubring K) (co : ConstantsIn O)
    (s : ℂ) (n w t : ResidueField O) : Prop :=
  let I := putConstant co (-s/2)
  let A := amp h s
  let d := shift h s
  ∃ r j u x y z : K,
    Reduces O r (G30 n) ∧ Reduces O j (G11 n) ∧ Reduces O u (G02 n w t I) ∧
    Reduces O x (C30 n t) ∧ Reduces O y (C11 n t) ∧ Reduces O z (C02 n w t I) ∧
    r*d^3+j*(d*A)+u*A^2=0 ∧ x*d^3+y*(d*A)+z*A^2=0

/-- Remaining stationary expansion and the transport of the actual next coefficient. -/
def StationaryJet (h : Ready u m) (O : ValuationSubring K) (co : ConstantsIn O)
    (s : ℂ) (t : ResidueField O) (H : ResidueField O) : Prop :=
  let I := putConstant co (-s/2)
  let η := (X h)⁻¹
  let z := (centre h s-2)/amp h s
  ∃ c₁ c₂ Y Y' : ResidueField O,
    Pair74 h O η 1 c₁ 0 ∧ Pair74 h O η 1 c₂ 0 ∧
    z ∈ intrinsic h ∧ Reduces O z Y ∧ Reduces O (η*δ z) Y' ∧
    t^3*Y=69*t^3+c₁*t^2+c₂*t-384*I ∧
    Y'= -8*Y-H/2+2048*I/t^3-16

theorem first (r : Remaining) {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0) (nw : w≠0)
    (obs : Observations h O co s n w t) :
    n=2 ∧ ∃ H, Reduces O (shift h s/amp h s) H ∧
      H = 1024*putConstant co (-s/2)/t^3+16-64*w/t ∧ ¬StationaryJet h O co s t H := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨a,na,_,np,dw,dt⟩ := coordinates r st g hw hu face dq data pole hp hq hn
  obtain ⟨r₀,j,u₀,x,y,z,hr,hj,hu₀,hx,hy,hz,G,C⟩ := obs
  obtain ⟨H,red,hG,hC⟩ := solve a na hr hj hu₀ hx hy hz G C (det_ne hn np face.nt)
  obtain ⟨two,hh⟩ := terminal hn np nw face.nt hG hC
  refine ⟨two,H,red,hh,?_⟩
  rintro ⟨c₁,c₂,Y,Y',d₁,d₂,mem,ry,ry',jet,flow⟩
  have dy : Pair74 h O (X h)⁻¹ 1 Y Y' :=
    ⟨_,mem,by rw [one_mul];exact ry,by rw [one_mul];exact ry'⟩
  apply transport g co face.nt dt dw (Pair74.cst co (-s/2)) d₁ d₂ dy jet
  rw [flow,hh]
  generalize putConstant co (-s/2) = I
  have nt := face.nt
  have l := div_mul_cancel₀ (1024*I) (pow_ne_zero 3 nt)
  have a := div_mul_cancel₀ (64*w) nt
  have b := div_mul_cancel₀ (2048*I) (pow_ne_zero 3 nt)
  linear_combination -l + t^2*a + 2*b

end QSR.Integration.Ord.AxisField.Lower.First2x
