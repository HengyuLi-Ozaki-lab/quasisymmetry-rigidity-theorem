import RawAE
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
namespace ConstAE
open FaceZ





open SmallAB
variable {F : Type} [Field F] [CharZero F] {z w x d a b l p q r : F}

noncomputable def v0 {F : Type} [Field F] (a b l p r z : F) :=
  -(z*r0 a b l p r +4*a*(a*b))/(4*a*(z+4))
noncomputable def v1 {F : Type} [Field F] (a b q z : F) :=
  -(z*r1 a b q)/(4*a*(z+4))
noncomputable def v2 {F : Type} [Field F] (a b l p r z : F) :=
  -(z*r2 a b l p r-8*a)/(4*a*(z+4))

theorem regularDx (na : a≠0) (nz : z+4≠0)
    (rad : Rad a b l p q r z w x d) :
    d= -3*w*x+v0 a b l p r z+v1 a b q z*w+v2 a b l p r z*w^2 := by
  have n := mul_ne_zero (mul_ne_zero (show (4:F)≠0 by norm_num) na) nz
  apply mul_left_cancel₀ n
  unfold v0 v1 v2
  unfold Rad at rad
  have e0 := mul_div_cancel₀ (-(z*r0 a b l p r +4*a*(a*b))) n
  have e1 := mul_div_cancel₀ (-(z*r1 a b q)) n
  have e2 := mul_div_cancel₀ (-(z*r2 a b l p r-8*a)) n
  linear_combination rad-e0-w*e1-w^2*e2

variable [Algebra ℂ (ResidueField O)] [CharZero (ResidueField O)]
  {M : IntermediateField ℂ K}
theorem regularLine
    (co : ConstantsIn O)
    (const : ∀ z:ℂ, DiffPair68 M δ O (algebraMap ℂ (ResidueField O) z) 0)
    (reg : ∀ z ∈ M, δ z/z ∈ O)
    {w x d : ResidueField O} {a b l p q r z : ℂ}
    (na : a≠0) (nz : z≠0) (ng : z+4≠0)
    (tr : Transcendental ℂ w)
    (hw : DiffPair68 M δ O w (-algebraMap ℂ (ResidueField O) (a*b)-w^2))
    (hx : DiffPair68 M δ O x d)
    (R : Rad (algebraMap ℂ (ResidueField O) a) (algebraMap ℂ (ResidueField O) b) (algebraMap ℂ (ResidueField O) l) (algebraMap ℂ (ResidueField O) p) (algebraMap ℂ (ResidueField O) q) (algebraMap ℂ (ResidueField O) r) (algebraMap ℂ (ResidueField O) z) w x d)
    (H : Hop (algebraMap ℂ (ResidueField O) (a*b)) (algebraMap ℂ (ResidueField O) z) w x d) :
    ∃ i α : ℂ, x=algebraMap ℂ (ResidueField O) i+algebraMap ℂ (ResidueField O) α*w := by
  have e := regularDx ((map_ne_zero _).mpr na)
    (show algebraMap ℂ (ResidueField O) z+4≠0 by rw [←map_ofNat (algebraMap ℂ (ResidueField O)) 4,←map_add];exact (map_ne_zero _).mpr ng) R
  let A := v0 a b l p r z
  let B := v1 a b q z
  let C := v2 a b l p r z
  have E : d= -3*w*x+algebraMap ℂ (ResidueField O) A+algebraMap ℂ (ResidueField O) B*w+algebraMap ℂ (ResidueField O) C*w^2 := by
    simpa only [A,B,C,v0,v1,v2,r0,r1,r2,map_div₀,map_mul,map_add,map_neg,
      map_ofNat,map_sub,map_pow] using e
  rw [E] at hx
  have n : 9*z≠0 := mul_ne_zero (by norm_num) nz
  apply affine co const reg (9*z) 0 (26-16*z) ((z-8)*A+2*(a*b)*(z-2))
    ((z-8)*B) ((z-8)*C+6*(z-1)) 0 (a*b) A B C n tr hw hx
  unfold SmallAB.residual
  simp only [map_mul,map_add,map_sub,map_zero,map_one,map_ofNat]
  unfold Hop at H
  rw [map_mul] at H
  linear_combination H-(algebraMap ℂ (ResidueField O) z-8)*E

end ConstAE
end QSR.Integration.Ord.AxisField.Lower
