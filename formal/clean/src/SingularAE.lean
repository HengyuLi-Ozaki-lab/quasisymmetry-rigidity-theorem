import RegularAE
import RiccatiAE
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





open EqualAD SmallAB
variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F]
  {a b l p q r : ℂ} {w x d : F}

theorem singularRad (na : a≠0) (nb : b≠0) (tr : Transcendental ℂ w)
    (R : Rad (algebraMap ℂ F a) (algebraMap ℂ F b) (algebraMap ℂ F l) (algebraMap ℂ F p) (algebraMap ℂ F q) (algebraMap ℂ F r) (-4) w x d) :
    2*p-(b*l-3)=0 ∧ q=0 ∧ 2*b*r-a*(b*l-4)=0 := by
  have v : algebraMap ℂ F (r2 a b l p r + 2*a)*w^2 + algebraMap ℂ F (r1 a b q)*w +
      algebraMap ℂ F (r0 a b l p r - a*(a*b))=0 := by
    unfold Rad r0 r1 r2 at R
    simp only [r0,r1,r2,map_pow,map_ofNat,map_add,map_mul,map_neg,map_sub]
    linear_combination -R/4
  obtain ⟨v2,v1,v0⟩ := quadTransN1r tr v
  unfold r2 at v2
  unfold r0 at v0
  unfold r1 at v1
  have z : a*b*l+2*a*p-5*a-4*b*r=0 := by
    apply mul_left_cancel₀ (mul_ne_zero na nb)
    linear_combination v0
  have p0 : 2*p-(b*l-3)=0 := by
    apply mul_left_cancel₀ na
    linear_combination -(2*v2+z)/3
  refine ⟨p0,(mul_eq_zero.mp v1).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) na) nb),?_⟩
  linear_combination v2+2*a*p0

theorem recoverSquare {A B C E : ℂ} (na : a≠0)
    (j : 24*(algebraMap ℂ F a)^2*((12*x-17*w)^2-71*w^2+20*(algebraMap ℂ F a)*(algebraMap ℂ F b))-
      16*(algebraMap ℂ F A+algebraMap ℂ F B*w+algebraMap ℂ F C*w^2+algebraMap ℂ F E*w^3)=0) :
    ∃ A B C E : ℂ, (12*x-17*w)^2=algebraMap ℂ F A+algebraMap ℂ F B*w+algebraMap ℂ F C*w^2+algebraMap ℂ F E*w^3 := by
  let v := 16/(24*a^2)
  refine ⟨v*A-20*a*b,v*B,v*C+71,v*E,?_⟩
  have n : 24*(algebraMap ℂ F a)^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ((map_ne_zero _).mpr na))
  have q : 24*(algebraMap ℂ F a)^2*algebraMap ℂ F v=16 := by
    simp only [v,map_div₀,map_mul,map_pow,map_ofNat]
    exact mul_div_cancel₀ _ n
  apply mul_left_cancel₀ n
  simp only [map_mul,map_add,map_sub,map_ofNat]
  linear_combination j-(algebraMap ℂ F A+algebraMap ℂ F B*w+algebraMap ℂ F C*w^2+algebraMap ℂ F E*w^3)*q

variable [Algebra ℂ (ResidueField O)] [CharZero (ResidueField O)]
  {M : IntermediateField ℂ K}
theorem singularLine
    (const : ∀ z:ℂ, DiffPair68 M δ O (algebraMap ℂ (ResidueField O) z) 0)
    (reg : ∀ z ∈ M, δ z/z ∈ O)
    {w x d t : ResidueField O} {A B C E : ℂ}
    (na : a≠0) (nb : b≠0) (tr : Transcendental ℂ w)
    (hw : DiffPair68 M δ O w (-algebraMap ℂ (ResidueField O) (a*b)-w^2))
    (hx : DiffPair68 M δ O x d)
    (R : Rad (algebraMap ℂ (ResidueField O) a) (algebraMap ℂ (ResidueField O) b) (algebraMap ℂ (ResidueField O) l) (algebraMap ℂ (ResidueField O) p) (algebraMap ℂ (ResidueField O) q) (algebraMap ℂ (ResidueField O) r) (-4) w x d)
    (H : Hop (algebraMap ℂ (ResidueField O) (a*b)) (-4) w x d)
    (rel : -4*t^2=1)
    (eq : Leading (algebraMap ℂ (ResidueField O) a) (algebraMap ℂ (ResidueField O) b) (algebraMap ℂ (ResidueField O) l) (algebraMap ℂ (ResidueField O) p) (algebraMap ℂ (ResidueField O) q) (algebraMap ℂ (ResidueField O) r)
      (algebraMap ℂ (ResidueField O) (pol0 a)) (algebraMap ℂ (ResidueField O) (pol1 a b q)) (algebraMap ℂ (ResidueField O) (pol2 a b l p r))
      (algebraMap ℂ (ResidueField O) A) (algebraMap ℂ (ResidueField O) B) (algebraMap ℂ (ResidueField O) C) (algebraMap ℂ (ResidueField O) E) w x x t d d) : x=w := by
  obtain ⟨hp,hq,hr⟩ := singularRad na nb tr R
  have j : 2*d+6*x^2-9*w*x+2*(algebraMap ℂ (ResidueField O) a)*(algebraMap ℂ (ResidueField O) b)+5*w^2=0 := by
    unfold Hop at H
    rw [map_mul] at H
    linear_combination -H/6
  have pr := congrArg (algebraMap ℂ (ResidueField O)) hp
  have qr := congrArg (algebraMap ℂ (ResidueField O)) hq
  have rr := congrArg (algebraMap ℂ (ResidueField O)) hr
  simp only [map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] at pr qr rr
  simp only [pol0,pol1,pol2,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat] at eq
  obtain ⟨a0,a1,a2,a3,sq⟩ := recoverSquare na (b:=b) (A:=A) (B:=B) (C:=C) (E:=E)
    (singularQuad rel eq pr qr rr j)
  apply specialX const reg (a*b) a0 a1 a2 a3 (mul_ne_zero na nb) tr hw hx _ sq
  rw [map_mul]
  linear_combination j

end ConstAE
end QSR.Integration.Ord.AxisField.Lower
