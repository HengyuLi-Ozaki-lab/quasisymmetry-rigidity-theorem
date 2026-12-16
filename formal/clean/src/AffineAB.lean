import SquareAB
import ReadAB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace SmallAB
open FaceZ



variable {M : IntermediateField ℂ K} [Algebra ℂ (ResidueField O)]

theorem linear (co : ConstantsIn O)
    (const : ∀ z:ℂ, DiffPair68 M δ O ((algebraMap ℂ (ResidueField O)) z) 0) (reg : ∀ z ∈ M, δ z/z ∈ O)
    (a b c d s t u v : ℂ) {w y : ResidueField O} (tr : Transcendental ℂ w)
    (dw : DiffPair68 M δ O w (-(algebraMap ℂ (ResidueField O)) s-w^2))
    (dy : DiffPair68 M δ O y (-3*w*y+(algebraMap ℂ (ResidueField O)) t+(algebraMap ℂ (ResidueField O)) u*w+(algebraMap ℂ (ResidueField O)) v*w^2))
    (quad : y^2 = (algebraMap ℂ (ResidueField O)) a + (algebraMap ℂ (ResidueField O)) b*w + (algebraMap ℂ (ResidueField O)) c*w^2 + (algebraMap ℂ (ResidueField O)) d*w^3) :
    ∃ i j : ℂ, y=(algebraMap ℂ (ResidueField O)) i + (algebraMap ℂ (ResidueField O)) j*w := by
  letI : CharZero (ResidueField O) := co.characteristic
  have z := dy.square.sub ((((const a).add ((const b).mul dw)).add
    ((const c).mul dw.square)).add ((const d).mul dw.cube))
  have q := z.vanish reg (sub_eq_zero.mpr quad)
  apply linear_of_jet tr a b c d s (2*t) (2*u) (2*v) quad
  simp only [map_mul,map_ofNat]
  linear_combination q + 6*w*quad

theorem affine (co : ConstantsIn O)
    (const : ∀ z:ℂ, DiffPair68 M δ O ((algebraMap ℂ (ResidueField O)) z) 0) (reg : ∀ z ∈ M, δ z/z ∈ O)
    (a b c d f g j s t u v : ℂ) (na : a ≠ 0)
    {w x : ResidueField O} (tr : Transcendental ℂ w)
    (dw : DiffPair68 M δ O w (-(algebraMap ℂ (ResidueField O)) s-w^2))
    (dx : DiffPair68 M δ O x (-3*w*x+(algebraMap ℂ (ResidueField O)) t+(algebraMap ℂ (ResidueField O)) u*w+(algebraMap ℂ (ResidueField O)) v*w^2))
    (eq : residual ((algebraMap ℂ (ResidueField O)) a) ((algebraMap ℂ (ResidueField O)) b) ((algebraMap ℂ (ResidueField O)) c) ((algebraMap ℂ (ResidueField O)) d) ((algebraMap ℂ (ResidueField O)) f) ((algebraMap ℂ (ResidueField O)) g) ((algebraMap ℂ (ResidueField O)) j) x w = 0) :
    ∃ i k : ℂ, x=(algebraMap ℂ (ResidueField O)) i + (algebraMap ℂ (ResidueField O)) k*w := by
  letI : CharZero (ResidueField O) := co.characteristic
  let y := (algebraMap ℂ (ResidueField O)) (2*a)*x+(algebraMap ℂ (ResidueField O)) b+(algebraMap ℂ (ResidueField O)) c*w
  have dy : DiffPair68 M δ O y (-3*w*y+(algebraMap ℂ (ResidueField O)) (2*a*t-c*s)+(algebraMap ℂ (ResidueField O)) (2*a*u+3*b)*w+(algebraMap ℂ (ResidueField O)) (2*a*v+2*c)*w^2) := by
    convert (((const (2*a)).mul dx).add (const b)).add ((const c).mul dw) using 1
    simp only [y,map_add,map_sub,map_mul,map_ofNat]
    ring
  have eqy : y^2 = (algebraMap ℂ (ResidueField O)) (b^2-4*a*d)+(algebraMap ℂ (ResidueField O)) (2*b*c-4*a*f)*w + (algebraMap ℂ (ResidueField O)) (c^2-4*a*g)*w^2 + (algebraMap ℂ (ResidueField O)) (-4*a*j)*w^3 := by
    unfold residual at eq
    simp only [y,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat]
    linear_combination (4*(algebraMap ℂ (ResidueField O)) a)*eq
  obtain ⟨i,k,r⟩ := linear co const reg _ _ _ _ _ _ _ _ tr dw dy eqy
  refine ⟨(i-b)/(2*a),(k-c)/(2*a),?_⟩
  simp only [map_div₀,map_mul,map_sub,map_ofNat]
  have n := (map_ne_zero (algebraMap ℂ (ResidueField O))).mpr na
  simp only [y,map_mul,map_ofNat] at r
  field_simp
  linear_combination r

theorem constants (co : ConstantsIn O)
    (const : ∀ z:ℂ, DiffPair68 M δ O ((algebraMap ℂ (ResidueField O)) z) 0) (reg : ∀ z ∈ M, δ z/z ∈ O)
    (s t u v i j : ℂ) {w x : ResidueField O} (tr : Transcendental ℂ w)
    (dw : DiffPair68 M δ O w (-(algebraMap ℂ (ResidueField O)) s-w^2))
    (dx : DiffPair68 M δ O x (-3*w*x+(algebraMap ℂ (ResidueField O)) t+(algebraMap ℂ (ResidueField O)) u*w+(algebraMap ℂ (ResidueField O)) v*w^2))
    (eq : x = (algebraMap ℂ (ResidueField O)) i + (algebraMap ℂ (ResidueField O)) j*w) : 2*j=v ∧ 3*i=u ∧ j*s+t=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have q := (dx.sub ((const i).add ((const j).mul dw))).vanish reg (sub_eq_zero.mpr eq)
  have a : (algebraMap ℂ (ResidueField O)) (v-2*j)*w^2+(algebraMap ℂ (ResidueField O)) (u-3*i)*w+(algebraMap ℂ (ResidueField O)) (j*s+t)=0 := by
    simp only [map_mul,map_add,map_sub,map_ofNat]
    linear_combination q + 3*w*eq
  obtain ⟨ha,hb,hc⟩ := quadTransN1r tr a
  exact ⟨(sub_eq_zero.mp ha).symm,(sub_eq_zero.mp hb).symm,hc⟩

end SmallAB
end QSR.Integration.Ord.AxisField.Lower
