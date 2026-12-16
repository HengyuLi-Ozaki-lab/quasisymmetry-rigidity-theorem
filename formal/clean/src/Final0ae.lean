import ReadG20ae
import ReadR20ad
import ReadH20ad
import Core0ad
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGd Faint0ab
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}

theorem positive {z : ℚ} (hz : z<1/2) :
    0 < -32*z^3+216*z^2-378*z+185 := by
  rw [show -32*z^3+216*z^2-378*z+185 =
        4*(1-2*z)^3+42*(1-2*z)^2+93*(1-2*z)+46 by ring]
  have h : 0<1-2*z := by linarith
  positivity

theorem weakImpossible {F : Type} [Field F] [CharZero F] {a b p r j c : F}
    (na : a≠0) (nv : ν<1/2) (sj : j^2= -1)
    (er : coreR2 a b p r (ν:F) j c=0)
    (eh : coreH2 a b p r (ν:F) j c=0)
    (eg : coreG2 a b p r (ν:F) j c=0) : False := by
  let z : F := ν
  let x := j*c*a
  let y := 2*a*p-b*r
  have nz : (z-1)≠0 := by
    have d : ((ν-1:ℚ):F)≠0 := Rat.cast_ne_zero.mpr (by linarith)
    push_cast at d
    exact d
  have np : (2*z-1)≠0 := by
    have d : ((2*ν-1:ℚ):F)≠0 := Rat.cast_ne_zero.mpr (by linarith)
    push_cast at d
    exact d
  have nc : -32*z^3+216*z^2-378*z+185≠0 := by
    have d : ((-32*ν^3+216*ν^2-378*ν+185:ℚ):F)≠0 :=
      Rat.cast_ne_zero.mpr (positive nv).ne'
    push_cast at d
    exact d
  unfold coreR2 at er
  unfold coreH2 at eh
  unfold coreG2 at eg
  have r0 : 8*(4*z^2-5*z+1)*x-y+a*(4*z-2)=0 := by
    unfold x y z
    linear_combination er/2
  have h0 : (-64*z^3+64*z^2+136*z-136)*x+(-8*a*z^2+12*a*z-3*a)+y=0 := by
    have ed := (mul_eq_zero.mp eh).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) na) nz)
    unfold x y z
    linear_combination j*ed+(-8*a*(ν:F)^2+12*a*ν+2*a*p-3*a-b*r)*sj
  have g0 : (-64*z^4-2000*z^3+4952*z^2-4020*z+1132)*x+
      (-28*z^2+107*z-68)*y+a*(-8*z^3-142*z^2+189*z-61)=0 :=
    by simpa only [x,y,z,mul_assoc] using (mul_eq_zero.mp eg).resolve_left (mul_ne_zero (by norm_num) na)
  apply (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-36:F)≠0) na) nz) np) nc)
  linear_combination
    (-32*(z-1)*(2*z^2-z-4))*g0+
    (12*(z-1)*(2*z+1)*(40*z^2-86*z+49))*h0+
    ((-32*(z-1)*(2*z^2-z-4))*(-28*z^2+107*z-68)+
      12*(z-1)*(2*z+1)*(40*z^2-86*z+49))*r0

theorem Weak.impossible (r : Remaining) (rows : FieldRows h r) (f : Weak h O e i ν ι) :
    False := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  obtain ⟨hl,hq,mt⟩ := f.deep r rows
  have van : (2:ℕ)≠0 → m.lam=0 ∧ r.p₂ 1=0 := fun _ => ⟨hl,hq⟩
  have hv := Reduces.self (⟨_,mt⟩:O)
  have na : putConstant f.co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  exact weakImpossible na f.lt f.sqi (readR2 r rows f van hv)
    (readH2 r rows f van hv) (readG2 r rows f van hv)

theorem mass_integral {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (ik : Reduces O (k h) 0) : EndW0r.mass h ∈ O := by
  by_contra out
  obtain ⟨_,_,_,f⟩ := atWeak gen rank r rows co out ik
  exact f.impossible r rows

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
