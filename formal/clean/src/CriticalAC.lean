import FinalAB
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
namespace SmallAC
open FaceZ




noncomputable def gradY {F : Type} [CommRing F] (c H w y : F) :=
  (2*H-1)*w*y+2*(H-1)*((4*H-3)*w^2-c)-y^2

noncomputable def corr {F : Type} [CommRing F] (c H w y : F) :=
  (6*H-4)*c+(4-12*H)*w*y+(12*H^2-26*H+13)*w^2

noncomputable def loss {F : Type} [CommRing F] (c H w y : F) :=
  (9-8*H)*c+4*y^2+6*y*w+(32*H^2-54*H+22)*w^2

noncomputable def gradZ {F : Type} [CommRing F] (c H w y z : F) :=
  (2*(H*w-y)-3*w)*z-loss c H w y

noncomputable def normTerm {F : Type} [CommRing F] (c H w Z : F) :=
  2*Z^2+((10-4*H)*w^2-2*c)*Z+(20*H^2-38*H+18)*(w^2)^2-3*c*w^2-c^2

noncomputable def lin {F : Type} [CommRing F] (c H w : F) :=
  -6*c^2-8*c*H*w^2+8*c*w^2+72*H^2*w^4-112*H*w^4+10*w^4

noncomputable def offset {F : Type} [CommRing F] (c H w : F) :=
  -3*c^3+6*c^2*H*w^2-6*c^2*w^2-28*c*H^2*w^4+44*c*H*w^4-c*w^4-
    72*H^3*w^6+112*H^2*w^6-10*H*w^6-30*w^6

variable {c H w y z : ResidueField O}

theorem necessity [CharZero (ResidueField O)] (reg : ∀ z∈intrinsic h, δ z/z∈O)
    (hc : DiffPair68 (intrinsic h) δ O c 0)
    (ht : DiffPair68 (intrinsic h) δ O H 0)
    (hw : DiffPair68 (intrinsic h) δ O w (-c-w^2))
    (hy : DiffPair68 (intrinsic h) δ O y (gradY c H w y))
    (hz : DiffPair68 (intrinsic h) δ O z (gradZ c H w y z))
    (eq : w*z=corr c H w y) : (3*H-2)*normTerm c H w (w*y)=0 := by
  have i := DiffPair68.num (intrinsic h) δ O
  have u := ((((i 6).mul ht).sub (i 4)).mul hc).add
    (((((i 4).sub ((i 12).mul ht)).mul hw).mul hy))
  have v := ((((i 12).mul ht.square).sub ((i 26).mul ht)).add (i 13)).mul hw.square
  have j := (hw.mul hz).sub (u.add v)
  simp only [Nat.cast_ofNat] at j
  have d := j.vanish reg (sub_eq_zero.mpr eq)
  unfold gradZ loss gradY at d
  unfold corr at eq
  unfold normTerm
  apply mul_left_cancel₀ (show (2:ResidueField O)≠0 by norm_num)
  linear_combination w*d - (-c-w^2+w*(2*(H*w-y)-3*w))*eq

theorem normalLinear (reg : ∀ z∈intrinsic h, δ z/z∈O)
    (hc : DiffPair68 (intrinsic h) δ O c 0)
    (ht : DiffPair68 (intrinsic h) δ O H 0)
    (hw : DiffPair68 (intrinsic h) δ O w (-c-w^2))
    (hy : DiffPair68 (intrinsic h) δ O y (gradY c H w y))
    (eq : normTerm c H w (w*y)=0) :
    lin c H w*(w*y)+offset c H w=0 := by
  have i := DiffPair68.num (intrinsic h) δ O
  have Z := hw.mul hy
  have u := ((i 2).mul Z.square).add
    (((((i 10).sub ((i 4).mul ht)).mul hw.square).sub ((i 2).mul hc)).mul Z)
  have v := ((((i 20).mul ht.square).sub ((i 38).mul ht)).add (i 18)).mul hw.square.square
  have j := ((u.add v).sub (((i 3).mul hc).mul hw.square)).sub hc.square
  simp only [Nat.cast_ofNat] at j
  have d := j.vanish reg eq
  unfold gradY at d
  unfold normTerm at eq
  unfold lin offset
  linear_combination w*d-(-3*c+2*H*w^2+w^2-2*w*y)*eq

open Polynomial
theorem inconsistent {F : Type} [Field F] [Algebra ℂ F] [CharZero F] {C H : ℂ}
    {w Z : F} (tr : Transcendental ℂ w) (nc : C≠0)
    (a : normTerm (algebraMap ℂ F C) (algebraMap ℂ F H) w Z=0)
    (b : lin (algebraMap ℂ F C) (algebraMap ℂ F H) w*Z+
      offset (algebraMap ℂ F C) (algebraMap ℂ F H) w=0) : False := by
  let c := Polynomial.C C
  let d := Polynomial.C H
  let X := (Polynomial.X : Polynomial ℂ)
  let p := lin c d X
  let m := offset c d X
  let r := 2*m^2-((10-4*d)*X^2-2*c)*m*p+
    ((20*d^2-38*d+18)*(X^2)^2-3*c*X^2-c^2)*p^2
  have k : r=0 := by
    apply SmallAB.inj tr
    simp only [r,p,m,c,d,X,lin,offset,map_neg,map_sub,map_add,map_mul,map_pow,
      map_ofNat,aeval_C,aeval_X,map_zero]
    unfold normTerm at a
    let v := lin (algebraMap ℂ F C) (algebraMap ℂ F H) w
    let u := offset (algebraMap ℂ F C) (algebraMap ℂ F H) w
    change 2*u^2-((10-4*algebraMap ℂ F H)*w^2-2*algebraMap ℂ F C)*u*v+
      ((20*(algebraMap ℂ F H)^2-38*algebraMap ℂ F H+18)*(w^2)^2-
       3*(algebraMap ℂ F C)*w^2-(algebraMap ℂ F C)^2)*v^2=0
    change v*Z+u=0 at b
    linear_combination v^2*a+
      (2*(u-v*Z)-((10-4*algebraMap ℂ F H)*w^2-2*algebraMap ℂ F C)*v)*b
  have v := congrArg (fun f : Polynomial ℂ => Polynomial.eval 0 f) k
  simp only [r,p,m,c,d,X,lin,offset,eval_neg,eval_sub,eval_add,eval_mul,eval_pow,
    eval_ofNat,eval_C,eval_X,eval_zero] at v
  apply (mul_ne_zero (show (18:ℂ)≠0 by norm_num) (pow_ne_zero 6 nc))
  linear_combination v

end SmallAC
end QSR.Integration.Ord.AxisField.Lower
