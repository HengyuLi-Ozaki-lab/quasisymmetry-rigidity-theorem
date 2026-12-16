import Factor2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {p t C d j w L v : ResidueField O}

theorem solveQ2n (co : ConstantsIn O) (g : Tangent69 h O η)
    (np : p+2≠0) (dp : Pair74 h O η 1 p (-p*(p+2)))
    (nt : t≠0) (dt : Pair74 h O η 1 t (t*(2-p)))
    {x y : ResidueField O} (dx : Pair74 h O η 1 x 0) (dy : Pair74 h O η 1 y 0)
    (e : 24*t*x+(p+2)^2*y=0) :
    x=0 ∧ y=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have a := dp.add (num2g (h:=h) (η:=η) co 2)
  have b := ((dt.num 24).times dx).add ((a.times a).times dy)
  simp only [Nat.cast_ofNat,←sq] at b
  have z := b.zero g e
  have u : 24*t*(p+2)*x=0 := by linear_combination z+2*p*e
  have x0 := (mul_eq_zero.mp u).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) nt) np)
  rw [x0,mul_zero,zero_add] at e
  exact ⟨x0,(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ np)⟩

theorem factors2n {F : Type} [Field F] [CharZero F] {C d j w L v : F}
    (h1 : factorF2n C d j w L=0) (cg : C*factorG2n C d j w=0)
    (hd : 4*(d+C)-20*w=0)
    (z : factorR2n C d j w L v+24*factorG2n C d j w=0) :
    (v+2*w^2-j*w)*(v+2*w^2+4*j*w)=0 := by
  have eq : d=5*w-C := by linear_combination hd/4
  subst d
  let G := factorG2n C (5*w-C) j w
  have gg : G= -w*(3*C+8*j) := by unfold G factorG2n;ring
  have e : 32*(v+2*w^2-j*w)-60*C*w=0 := by
    unfold factorF2n at h1
    unfold factorG2n factorR2n at z
    linear_combination z-2*h1
  have u : v+2*w^2-j*w=15*C*w/8 := by linear_combination e/32
  have r : v+2*w^2+4*j*w= -5*G/8 := by linear_combination u+5*gg/8
  rw [u,r]
  change C*G=0 at cg
  linear_combination -75*w*cg/64

theorem product2n (co : ConstantsIn O) (g : Tangent69 h O η)
    (np : p+2≠0) (dp : Pair74 h O η 1 p (-p*(p+2)))
    (nt : t≠0) (dt : Pair74 h O η 1 t (t*(2-p)))
    (hC : Pair74 h O η 1 C 0) (hd : Pair74 h O η 1 d 0)
    (hj : Pair74 h O η 1 j 0) (hw : Pair74 h O η 1 w 0)
    (hL : Pair74 h O η 1 L 0) (hv : Pair74 h O η 1 v 0)
    (f : factorF2n C d j w L=0) (pg : p*factorG2n C d j w=0)
    (cg : C*factorG2n C d j w=0) (q : factorQ2n p t C d j w L v=0) :
    (v+2*w^2-j*w)*(v+2*w^2+4*j*w)=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have dG := (ratesFG2n hC hd hj hw hL).2
  have dR := ratesR2n hC hd hj hw hL hv
  have x := subW1e ((hd.add hC).num 4) (hw.num 20)
  have y := dR.add (dG.num 24)
  simp only [Nat.cast_ofNat,zero_add,zero_mul,mul_zero,sub_zero] at x y
  have z := solveQ2n co g np dp nt dt x y (by
    unfold factorQ2n at q
    linear_combination q + 2*p*(p+2)^2*pg)
  exact factors2n f cg z.1 z.2

theorem impossible2n {F : Type} [Field F] [Algebra ℂ F] {w : F}
    (a b j : ℂ) (tr : Transcendental ℂ w)
    (z : (algebraMap ℂ F a*algebraMap ℂ F b+2*w^2-algebraMap ℂ F j*w)*
      (algebraMap ℂ F a*algebraMap ℂ F b+2*w^2+4*algebraMap ℂ F j*w)=0) : False := by
  rcases mul_eq_zero.mp z with f|f
  · have e := quadTransN1r (A:=2) (B:=-j) (C₀:=a*b) tr (by
      rw [map_ofNat,map_neg,map_mul]
      linear_combination f)
    norm_num at e
  · have e := quadTransN1r (A:=2) (B:=4*j) (C₀:=a*b) tr (by
      simp only [map_ofNat,map_mul]
      linear_combination f)
    norm_num at e

end QSR.Integration.Ord.AxisField.Lower
