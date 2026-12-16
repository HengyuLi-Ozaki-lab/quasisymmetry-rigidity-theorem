import TopAF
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
namespace LastAF
open FaceZ





structure Vars (O : ValuationSubring K) (rho c w x y U d e : K) (s z a b i j l : ResidueField O) : Prop where
  nz : rho≠0
  rrho : Reduces O rho 0
  rc : Reduces O c s
  rw : Reduces O w z
  raa : Reduces O ((x-2/3*w)/rho) a
  rbb : Reduces O ((y-2/3*w)/rho) b
  rcc : Reduces O ((U+1)/rho) i
  rdd : Reduces O ((d+2/3*(c+w^2))/rho) j
  ree : Reduces O ((e+2/3*(c+w^2))/rho) l

variable {rho c w x y U d e : K} {s ω A B' C D E : ResidueField O}

noncomputable def shiftR {F : Type} [Field F] (c w aa bb cc dd ee rho : F) :=
  -24*aa*bb*cc*rho^2 + 24*aa*bb*rho - 10*aa*cc*rho*w + 19*aa*w + 24*bb^2*cc*rho^2 - 24*bb^2*rho + 46*bb*cc*rho*w - 46*bb*w - 5*c*cc + 12*cc*ee*rho + 10*cc*w^2 + 3*dd - 12*ee

noncomputable def linR {F : Type} [Field F] (c w aa bb cc dd ee : F) :=
  19*aa*w - 46*bb*w - 5*c*cc + 10*cc*w^2 + 3*dd - 12*ee

theorem calR (nz : rho≠0) (c w aa bb cc dd ee : K) :
    shiftR c w aa bb cc dd ee rho =
      3*topR c w (2/3*w+rho*aa) (2/3*w+rho*bb) (-1+rho*cc)
        (-(2/3)*(c+w^2)+rho*dd) (-(2/3)*(c+w^2)+rho*ee)/rho := by
  apply (eq_div_iff nz).mpr
  unfold shiftR topR
  ring

theorem expandR (z : Vars O rho c w x y U d e s ω A B' C D E) :
    Reduces O (3*topR c w x y U d e/rho) (linR s ω A B' C D E) := by
  have g := ((((((((((((((((((num O 24).neg).mul z.raa).mul z.rbb).mul z.rcc).mul (z.rrho.pow 2)).add ((((num O 24).mul z.raa).mul z.rbb).mul z.rrho)).sub (((((num O 10).mul z.raa).mul z.rcc).mul z.rrho).mul z.rw)).add (((num O 19).mul z.raa).mul z.rw)).add ((((num O 24).mul (z.rbb.pow 2)).mul z.rcc).mul (z.rrho.pow 2))).sub (((num O 24).mul (z.rbb.pow 2)).mul z.rrho)).add (((((num O 46).mul z.rbb).mul z.rcc).mul z.rrho).mul z.rw)).sub (((num O 46).mul z.rbb).mul z.rw)).sub (((num O 5).mul z.rc).mul z.rcc)).add ((((num O 12).mul z.rcc).mul z.ree).mul z.rrho)).add (((num O 10).mul z.rcc).mul (z.rw.pow 2))).add ((num O 3).mul z.rdd)).sub ((num O 12).mul z.ree))
  simp only [Nat.cast_ofNat] at g
  change Reduces O (shiftR c w ((x-2/3*w)/rho) ((y-2/3*w)/rho) ((U+1)/rho)
    ((d+2/3*(c+w^2))/rho) ((e+2/3*(c+w^2))/rho) rho) (shiftR s ω A B' C D E 0) at g
  rw [calR z.nz,mul_div_cancel₀ _ z.nz,mul_div_cancel₀ _ z.nz,mul_div_cancel₀ _ z.nz,
    mul_div_cancel₀ _ z.nz,mul_div_cancel₀ _ z.nz,show 2/3*w+(x-2/3*w)=x by ring,show 2/3*w+(y-2/3*w)=y by ring,
    show (-1:K)+(U+1)=U by ring,show -(2/3)*(c+w^2)+(d+2/3*(c+w^2))=d by ring,
    show -(2/3)*(c+w^2)+(e+2/3*(c+w^2))=e by ring] at g
  convert g using 1
  unfold shiftR linR
  ring

noncomputable def shiftH {F : Type} [Field F] (c w aa bb cc dd ee rho : F) :=
  24*aa^2*rho + 48*aa*bb*cc*rho^2 - 42*aa*bb*rho + 20*aa*cc*rho*w - 20*aa*w - 48*bb^2*cc*rho^2 + 45*bb^2*rho - 14*bb*cc*rho*w + 11*bb*w + 4*c*cc - 24*cc*ee*rho + 2*cc*w^2 + 6*dd + 21*ee

noncomputable def linH {F : Type} [Field F] (c w aa bb cc dd ee : F) :=
  -20*aa*w + 11*bb*w + 4*c*cc + 2*cc*w^2 + 6*dd + 21*ee

theorem calH (nz : rho≠0) (c w aa bb cc dd ee : K) :
    shiftH c w aa bb cc dd ee rho =
      3*topH c w (2/3*w+rho*aa) (2/3*w+rho*bb) (-1+rho*cc)
        (-(2/3)*(c+w^2)+rho*dd) (-(2/3)*(c+w^2)+rho*ee)/rho := by
  apply (eq_div_iff nz).mpr
  unfold shiftH topH
  ring

theorem expandH (z : Vars O rho c w x y U d e s ω A B' C D E) :
    Reduces O (3*topH c w x y U d e/rho) (linH s ω A B' C D E) := by
  have g := ((((((((((((((((num O 24).mul (z.raa.pow 2)).mul z.rrho).add (((((num O 48).mul z.raa).mul z.rbb).mul z.rcc).mul (z.rrho.pow 2))).sub ((((num O 42).mul z.raa).mul z.rbb).mul z.rrho)).add (((((num O 20).mul z.raa).mul z.rcc).mul z.rrho).mul z.rw)).sub (((num O 20).mul z.raa).mul z.rw)).sub ((((num O 48).mul (z.rbb.pow 2)).mul z.rcc).mul (z.rrho.pow 2))).add (((num O 45).mul (z.rbb.pow 2)).mul z.rrho)).sub (((((num O 14).mul z.rbb).mul z.rcc).mul z.rrho).mul z.rw)).add (((num O 11).mul z.rbb).mul z.rw)).add (((num O 4).mul z.rc).mul z.rcc)).sub ((((num O 24).mul z.rcc).mul z.ree).mul z.rrho)).add (((num O 2).mul z.rcc).mul (z.rw.pow 2))).add ((num O 6).mul z.rdd)).add ((num O 21).mul z.ree))
  simp only [Nat.cast_ofNat] at g
  change Reduces O (shiftH c w ((x-2/3*w)/rho) ((y-2/3*w)/rho) ((U+1)/rho)
    ((d+2/3*(c+w^2))/rho) ((e+2/3*(c+w^2))/rho) rho) (shiftH s ω A B' C D E 0) at g
  rw [calH z.nz,mul_div_cancel₀ _ z.nz,mul_div_cancel₀ _ z.nz,mul_div_cancel₀ _ z.nz,
    mul_div_cancel₀ _ z.nz,mul_div_cancel₀ _ z.nz,show 2/3*w+(x-2/3*w)=x by ring,show 2/3*w+(y-2/3*w)=y by ring,
    show (-1:K)+(U+1)=U by ring,show -(2/3)*(c+w^2)+(d+2/3*(c+w^2))=d by ring,
    show -(2/3)*(c+w^2)+(e+2/3*(c+w^2))=e by ring] at g
  convert g using 1
  unfold shiftH linH
  ring

noncomputable def shiftJ {F : Type} [Field F] (c w aa bb cc dd ee rho : F) :=
  96*aa^2*cc^2*rho^3 - 180*aa^2*cc*rho^2 + 93*aa^2*rho - 144*aa*bb*cc^2*rho^3 + 318*aa*bb*cc*rho^2 - 174*aa*bb*rho - 100*aa*cc^2*rho^2*w + 122*aa*cc*rho*w + 5*aa*w + 192*bb^2*cc^2*rho^3 - 381*bb^2*cc*rho^2 + 189*bb^2*rho + 70*bb*cc^2*rho^2*w - 29*bb*cc*rho*w - 41*bb*w + 10*c*cc^2*rho - 4*c*cc - 24*cc^2*dd*rho^2 + cc^2*rho*w^2 + 12*cc*dd*rho + 3*cc*ee*rho + cc*w^2 + 12*dd - 3*ee

noncomputable def linJ {F : Type} [Field F] (c w aa bb cc dd ee : F) :=
  5*aa*w - 41*bb*w - 4*c*cc + cc*w^2 + 12*dd - 3*ee

theorem calJ (nz : rho≠0) (c w aa bb cc dd ee : K) :
    shiftJ c w aa bb cc dd ee rho =
      topJ c w (2/3*w+rho*aa) (2/3*w+rho*bb) (-1+rho*cc)
        (-(2/3)*(c+w^2)+rho*dd) (-(2/3)*(c+w^2)+rho*ee)/rho := by
  apply (eq_div_iff nz).mpr
  unfold shiftJ topJ
  ring

theorem expandJ (z : Vars O rho c w x y U d e s ω A B' C D E) :
    Reduces O (topJ c w x y U d e/rho) (linJ s ω A B' C D E) := by
  have g := (((((((((((((((((((((((((((num O 96).mul (z.raa.pow 2)).mul (z.rcc.pow 2)).mul (z.rrho.pow 3)).sub ((((num O 180).mul (z.raa.pow 2)).mul z.rcc).mul (z.rrho.pow 2))).add (((num O 93).mul (z.raa.pow 2)).mul z.rrho)).sub (((((num O 144).mul z.raa).mul z.rbb).mul (z.rcc.pow 2)).mul (z.rrho.pow 3))).add (((((num O 318).mul z.raa).mul z.rbb).mul z.rcc).mul (z.rrho.pow 2))).sub ((((num O 174).mul z.raa).mul z.rbb).mul z.rrho)).sub (((((num O 100).mul z.raa).mul (z.rcc.pow 2)).mul (z.rrho.pow 2)).mul z.rw)).add (((((num O 122).mul z.raa).mul z.rcc).mul z.rrho).mul z.rw)).add (((num O 5).mul z.raa).mul z.rw)).add ((((num O 192).mul (z.rbb.pow 2)).mul (z.rcc.pow 2)).mul (z.rrho.pow 3))).sub ((((num O 381).mul (z.rbb.pow 2)).mul z.rcc).mul (z.rrho.pow 2))).add (((num O 189).mul (z.rbb.pow 2)).mul z.rrho)).add (((((num O 70).mul z.rbb).mul (z.rcc.pow 2)).mul (z.rrho.pow 2)).mul z.rw)).sub (((((num O 29).mul z.rbb).mul z.rcc).mul z.rrho).mul z.rw)).sub (((num O 41).mul z.rbb).mul z.rw)).add ((((num O 10).mul z.rc).mul (z.rcc.pow 2)).mul z.rrho)).sub (((num O 4).mul z.rc).mul z.rcc)).sub ((((num O 24).mul (z.rcc.pow 2)).mul z.rdd).mul (z.rrho.pow 2))).add (((z.rcc.pow 2).mul z.rrho).mul (z.rw.pow 2))).add ((((num O 12).mul z.rcc).mul z.rdd).mul z.rrho)).add ((((num O 3).mul z.rcc).mul z.ree).mul z.rrho)).add (z.rcc.mul (z.rw.pow 2))).add ((num O 12).mul z.rdd)).sub ((num O 3).mul z.ree))
  simp only [Nat.cast_ofNat] at g
  change Reduces O (shiftJ c w ((x-2/3*w)/rho) ((y-2/3*w)/rho) ((U+1)/rho)
    ((d+2/3*(c+w^2))/rho) ((e+2/3*(c+w^2))/rho) rho) (shiftJ s ω A B' C D E 0) at g
  rw [calJ z.nz,mul_div_cancel₀ _ z.nz,mul_div_cancel₀ _ z.nz,mul_div_cancel₀ _ z.nz,
    mul_div_cancel₀ _ z.nz,mul_div_cancel₀ _ z.nz,show 2/3*w+(x-2/3*w)=x by ring,show 2/3*w+(y-2/3*w)=y by ring,
    show (-1:K)+(U+1)=U by ring,show -(2/3)*(c+w^2)+(d+2/3*(c+w^2))=d by ring,
    show -(2/3)*(c+w^2)+(e+2/3*(c+w^2))=e by ring] at g
  convert g using 1
  unfold shiftJ linJ
  ring

end LastAF
end QSR.Integration.Ord.AxisField.Lower
