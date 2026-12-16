import ModelAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.JointAR
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL RawAP

variable {F : Type} [_root_.Field F]

noncomputable def flowB (n t w L x y r f g q η : F) :=
  (-g+(12*y-58*x+18*η*x^2)*mu n t w L+(-182+η*(12*y-58*x+18*η*x^2))*r-
    6*x*MixedAK.h0 n t w L-(40+6*η*x)*f+(6*n+56)*q)/6

theorem flowB_zero (n t w L x y r f g q : F) :
    flowB n t w L x y r f g q 0 = corrB n t w L x y r f g q := by
  unfold flowB corrB
  ring

noncomputable def flowM (n t w L x a d r dr : F) :=
  dMu n t w L x a d-x*mu n t w L+dr+4*r


theorem muVal_read {n t w L : K} {n₀ t₀ w₀ L₀ : ResidueField O}  
    (hn : Reduces O n n₀) (ht : Reduces O t t₀) (hw : Reduces O w w₀) (hL : Reduces O L L₀) :
    Reduces O (mu n t w L) (mu n₀ t₀ w₀ L₀) := by
  unfold mu
  simpa only [Nat.cast_ofNat] using 
    ((((((num O 128).neg).mul hL).mul hn).sub (ht.mul (hn.add (num O 6)))).add (hw.mul (((num O 10).mul hn).sub (num O 20))))

theorem dMu_read {n t w L x a d : K} {n₀ t₀ w₀ L₀ x₀ a₀ d₀ : ResidueField O}  
    (hn : Reduces O n n₀) (ht : Reduces O t t₀) (hw : Reduces O w w₀) (hL : Reduces O L L₀) (hx : Reduces O x x₀) (ha : Reduces O a a₀) (hd : Reduces O d d₀) :
    Reduces O (dMu n t w L x a d) (dMu n₀ t₀ w₀ L₀ x₀ a₀ d₀) := by
  unfold dMu
  simpa only [Nat.cast_ofNat] using 
    (((((((num O 128).neg).mul (((((num O 2).mul hx).mul hL).mul hn).add (hL.mul ha))).add ((hx.mul ht).mul (hn.add (num O 6)))).sub (ht.mul ha)).add (hd.mul (((num O 10).mul hn).sub (num O 20)))).add (((num O 10).mul hw).mul ha))

theorem dGap_read {n t w ζ L x a d r : K} {n₀ t₀ w₀ ζ₀ L₀ x₀ a₀ d₀ r₀ : ResidueField O} (co : ConstantsIn O) (nn : n₀ ≠ 0)
    (hn : Reduces O n n₀) (ht : Reduces O t t₀) (hw : Reduces O w w₀) (hζ : Reduces O ζ ζ₀) (hL : Reduces O L L₀) (hx : Reduces O x x₀) (ha : Reduces O a a₀) (hd : Reduces O d d₀) (hr : Reduces O r r₀) :
    Reduces O (dGap n t w ζ L x a d r) (dGap n₀ t₀ w₀ ζ₀ L₀ x₀ a₀ d₀ r₀) := by
  letI : CharZero (ResidueField O) := co.characteristic
  unfold dGap
  simpa only [Nat.cast_ofNat] using 
    (((((((((num O 96).mul hx).mul hL).add (hx.mul ht)).sub ((num O 13).mul hd)).add ((((((num O 5).mul hx).mul ht).add ((num O 30).mul hd)).sub ((num O 3).mul hr)).div hn nn)).sub (((((((num O 5).neg).mul ht).add ((num O 30).mul hw)).add ((num O 3).mul hζ)).mul ha).div (hn.pow 2) (pow_ne_zero 2 nn))).add ((((num O 4).mul hx).mul ht).div (hn.pow 2) (pow_ne_zero 2 nn))).add ((((num O 8).mul ht).mul ha).div (hn.pow 3) (pow_ne_zero 3 nn)))

theorem leadX_read {n t w ξ L J : K} {n₀ t₀ w₀ ξ₀ L₀ J₀ : ResidueField O} (co : ConstantsIn O) (nn : n₀ ≠ 0)
    (hn : Reduces O n n₀) (ht : Reduces O t t₀) (hw : Reduces O w w₀) (hξ : Reduces O ξ ξ₀) (hL : Reduces O L L₀) (hJ : Reduces O J J₀) :
    Reduces O (leadX n t w ξ L J) (leadX n₀ t₀ w₀ ξ₀ L₀ J₀) := by
  letI : CharZero (ResidueField O) := co.characteristic
  unfold leadX ax
  simpa only [Nat.cast_ofNat] using 
    ((((((((((num O 4).neg).mul hJ).sub ((num O 48).mul hL)).sub ht).add ((num O 13).mul hw)).add ((((num O 3).mul ht).sub ((num O 30).mul hw)).div hn nn)).add (((num O 4).mul ht).div (hn.pow 2) (pow_ne_zero 2 nn))).div (num O 2) (by norm_num : (2:ResidueField O)≠0)).sub (((num O 6).mul hn).mul hξ))

theorem leadY_read {n t w ξ L J : K} {n₀ t₀ w₀ ξ₀ L₀ J₀ : ResidueField O} (co : ConstantsIn O) (nn : n₀ ≠ 0)
    (hn : Reduces O n n₀) (ht : Reduces O t t₀) (hw : Reduces O w w₀) (hξ : Reduces O ξ ξ₀) (hL : Reduces O L L₀) (hJ : Reduces O J J₀) :
    Reduces O (leadY n t w ξ L J) (leadY n₀ t₀ w₀ ξ₀ L₀ J₀) := by
  letI : CharZero (ResidueField O) := co.characteristic
  unfold leadY ay
  simpa only [Nat.cast_ofNat] using 
    (((((((((num O 4).neg).mul hJ).sub ((num O 48).mul hL)).sub ((num O 3).mul ht)).add ((num O 13).mul hw)).add ((ht.sub ((num O 30).mul hw)).div hn nn)).add (((num O 4).mul ht).div (hn.pow 2) (pow_ne_zero 2 nn))).sub (((num O 12).mul hn).mul hξ))

theorem gap_read {n t w ζ L J : K} {n₀ t₀ w₀ ζ₀ L₀ J₀ : ResidueField O} (co : ConstantsIn O) (nn : n₀ ≠ 0)
    (hn : Reduces O n n₀) (ht : Reduces O t t₀) (hw : Reduces O w w₀) (hζ : Reduces O ζ ζ₀) (hL : Reduces O L L₀) (hJ : Reduces O J J₀) :
    Reduces O (gap n t w ζ L J) (gap n₀ t₀ w₀ ζ₀ L₀ J₀) := by
  letI : CharZero (ResidueField O) := co.characteristic
  unfold gap
  simpa only [Nat.cast_ofNat] using 
    (((((((num O 4).mul hJ).add ((num O 48).mul hL)).sub ht).sub ((num O 13).mul hw)).add ((((((num O 5).neg).mul ht).add ((num O 30).mul hw)).add ((num O 3).mul hζ)).div hn nn)).sub (((num O 4).mul ht).div (hn.pow 2) (pow_ne_zero 2 nn)))

theorem flow_Read {n t w L J x y a d r dr f g q p : K}
    {N T W l j X Y A D R U F G Q : ResidueField O}
    (co : ConstantsIn O)
    (hn : Reduces O n N) (ht : Reduces O t T) (hw : Reduces O w W) (hl : Reduces O L l)
    (hj : Reduces O J j) (hx : Reduces O x X) (hy : Reduces O y Y)
    (ha : Reduces O a A) (hd : Reduces O d D) (hr : Reduces O r R) (hu : Reduces O dr U)
    (hf : Reduces O f F) (hg : Reduces O g G) (hp : Reduces O p (-2)) (he : Reduces O η 0) :
    Reduces O (dMu n t w L x a d-x*mu n t w L+dr-2*p*r) (flowM N T W l X A D R U) ∧
    Reduces O ((f+(dMu n t w L x a d-x*mu n t w L+dr-2*p*r)+(n+4)*r)/2)
       (corrQ N T W l X A D R U F) ∧
    (Reduces O q Q → Reduces O (flowB n t w L x y r f g q η) (corrB N T W l X Y R F G Q)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have dm := dMu_read hn ht hw hl hx ha hd
  have hm := muVal_read hn ht hw hl
  have hh := (MixedAK.base hn ht hw hl hj).1
  have c := num O
  have two : Reduces O 2 2 := by simpa using c 2
  have six : Reduces O 6 6 := by simpa using c 6
  have hd0 : Reduces O (dMu n t w L x a d-x*mu n t w L+dr-2*p*r) (flowM N T W l X A D R U) := by
    convert (((dm.sub (hx.mul hm)).add hu).sub ((two.mul hp).mul hr)) using 1
    unfold flowM
    ring
  refine ⟨hd0,?_,?_⟩
  · convert ((hf.add hd0).add ((hn.add (c 4)).mul hr)).div two (by norm_num) using 1 <;>
      dsimp only [corrQ,flowM] <;> push_cast <;> ring
  · intro hq
    have x0 := (((c 12).mul hy).sub ((c 58).mul hx)).add (((c 18).mul he).mul (hx.pow 2))
    have h0 := ((hg.neg.add (x0.mul hm)).add (((c 182).neg.add (he.mul x0)).mul hr))
    have h1 := ((h0.sub ((six.mul hx).mul hh)).sub (((c 40).add ((six.mul he).mul hx)).mul hf))
    rw [←flowB_zero]
    unfold flowB
    simpa only [Nat.cast_ofNat] using (h1.add (((six.mul hn).add (c 56)).mul hq)).div six (by norm_num)

end QSR.Integration.Ord.AxisField.Lower.JointAR
