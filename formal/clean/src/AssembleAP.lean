import ChartAP
import ThirdPAP
import ThirdHAP
import ThirdGAP
import IdPAP
import IdHAP
import IdGAP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAP
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK
theorem assemble {a b lam W T r5 r6 r7 r8 S Z L J H E z x y w1 w2 w3 : K}
    {α β ll g₅ g₆ g₇ g₈ σ Zr ξ l j i : ResidueField O}
    (co : ConstantsIn O)
    (ne : η≠0)
    (hz : Reduces O z n) (nn : n≠0)
    (hx : Wave O η x (-2) (-2) (ax n t w l j-6*n*ξ))
    (hy : Wave O η y 0 0 (ay n t w l j-12*n*ξ))
    (dy : Wave O η (η*δ y) 0 0 (qxAP n t (ax n t w l j-6*n*ξ) (ay n t w l j-12*n*ξ)))
    (sz : Wave O η (η*δ z) (z*(2-z)) (n*(2-n)) (mxAP n t w l ξ))
    (ddz : Wave O η (η*δ (η*δ z)) ((2-2*z)*(z*(2-z))) ((2-2*n)*(n*(2-n))) (uxAP n t w l ξ))
    (rz : Wave O η Z (S*T/(4*z)) Zr (-n*ξ*Zr))
    (na : α≠0) (nt : t≠0) (ns : σ≠0) (nz : Zr≠0)
    (sq : S^2= -4*a^2) (eid : S*T=Z*E) (je : J*S=a*(r5-4*lam)) (le : L*T^2=S) (he : H*S=a*lam)
    (ha : Reduces O a α)
    (hb : Reduces O b β)
    (hlam : Reduces O lam ll)
    (hW : Reduces O W w)
    (hT : Reduces O T t)
    (hr5 : Reduces O r5 g₅)
    (hr6 : Reduces O r6 g₆)
    (hr7 : Reduces O r7 g₇)
    (hr8 : Reduces O r8 g₈)
    (hS : Reduces O S σ)
    (hL : Reduces O L l)
    (hJ : Reduces O J j)
    (hH : Reduces O H i)
    (rh : Reduces O (MixedAK.h0 z T W L) (MixedAK.h0 n t w l)) (rb : Reduces O (b0 z T W L J) (b0 n t w l j))

    (hw1 : Reduces O w1 (σ/t-w^2-α*β))
    (hw2 : Reduces O w2 (-4*σ/t)) (hw3 : Reduces O w3 (24*σ/t))
    (stP : Tiny134 O (η^2) (2*(termP a T x S Z y (η*δ y) z (η*δ z) (η*δ (η*δ z)) +
      η*coefficientP2j a b lam W T r5 r6 r7 r8 x (y+2*x^2) (η*δ y+7*x*y+6*x^3) S Z
        (Z*(z-x)) (Z*(η*δ z-y+z*(z-x)))
        (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x))))) +
      η^2*thirdP2l a b lam W T r5 r6 r7 r8 x (y+2*x^2) (η*δ y+7*x*y+6*x^3) S Z
        (Z*(z-x)) (Z*(η*δ z-y+z*(z-x)))
        (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x)))) w1 w2 w3))
    (stH : Tiny134 O (η^2) (2*(termH a T x S Z y (η*δ y) z (η*δ z) (η*δ (η*δ z)) +
      η*coefficientH2j a b lam W T r5 r6 r7 r8 x (y+2*x^2) (η*δ y+7*x*y+6*x^3) S Z
        (Z*(z-x)) (Z*(η*δ z-y+z*(z-x)))
        (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x))))) +
      η^2*thirdH2l a b lam W T r5 r6 r7 r8 x (y+2*x^2) (η*δ y+7*x*y+6*x^3) S Z
        (Z*(z-x)) (Z*(η*δ z-y+z*(z-x)))
        (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x)))) w1 w2 w3))
    (stG : Tiny134 O (η^2) (2*(termG a T x S Z y (η*δ y) z (η*δ z) (η*δ (η*δ z)) +
      η*coefficientG2j a b lam W T r5 r6 r7 r8 x (y+2*x^2) (η*δ y+7*x*y+6*x^3) S Z
        (Z*(z-x)) (Z*(η*δ z-y+z*(z-x)))
        (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x))))) +
      η^2*thirdG2l a b lam W T r5 r6 r7 r8 x (y+2*x^2) (η*δ y+7*x*y+6*x^3) S Z
        (Z*(z-x)) (Z*(η*δ z-y+z*(z-x)))
        (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x)))) w1 w2 w3))

    : Reduces O ((eqM2g x z E (η*δ z)/η-mu z T W L)/η)
        (resP n t w ξ l j i (α*β) (constC α β ll g₆ g₇ g₈ w) (constD α β σ ll g₆ g₇ g₈ w)) ∧
    Reduces O ((rawH x z E y (η*δ y) (η*δ z) (η*δ (η*δ z))/η-MixedAK.h0 z T W L)/η)
        (resH n t w ξ l j i (α*β) (constC α β ll g₆ g₇ g₈ w) (constD α β σ ll g₆ g₇ g₈ w)) ∧
    Reduces O ((rawG x z E y (η*δ y) (η*δ z) (η*δ (η*δ z))/η-b0 z T W L J)/η)
        (resG n t w ξ l j i (α*β) (constC α β ll g₆ g₇ g₈ w) (constD α β σ ll g₆ g₇ g₈ w)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have hZ : z*(S*T/(4*z))*4=S*T := by
    have nz := hz.nonzero nn
    field_simp
    ring
  have two : Reduces O 2 2 := by simpa using num O 2
  have four : Reduces O 4 4 := by simpa using num O 4
  have six : Reduces O 6 6 := by simpa using num O 6
  have ez : n*Zr*4=σ*t := (hz.mul rz.base|>.mul four).unique (by rw [hZ];exact hS.mul hT)
  have eq : σ^2= -4*α^2 := (hS.pow 2).unique (by rw [sq];exact four.neg.mul (ha.pow 2))
  have ej : j*σ=α*(g₅-4*ll) := (hJ.mul hS).unique (by rw [je];exact ha.mul (hr5.sub (four.mul hlam)))
  have el : l*t^2=σ := (hL.mul (hT.pow 2)).unique (by rwa [le])
  have eh : i*σ=α*ll := (hH.mul hS).unique (by rw [he];exact ha.mul hlam)
  obtain ⟨p,h,g⟩ := ShiftedAH.value a b lam W T r5 r6 r7 r8 S (S*T/(4*z)) z L J hZ sq je le
  obtain ⟨hf,hj,h1',h2',h3'⟩ := RawAP.chart hz hx hy dy sz ddz rz
  have rW := Wave.zero η hW
  have rt := Wave.zero η hT
  have rn := Wave.zero η hz
  have rl := Wave.zero η hL
  have rj := Wave.zero η hJ
  have rμ : Reduces O (mu z T W L) (mu n t w l) := by
    convert (((((num O 128).neg.mul hL).mul hz).sub (hT.mul (hz.add six))).add
      (hW.mul (((num O 10).mul hz).sub (num O 20)))) using 1 <;> push_cast <;> rfl
  refine ⟨?_,?_,?_⟩
  · have u := (RawAP.waveP (Wave.zero η ha) (Wave.zero η hb) (Wave.zero η hlam) rW rt
      (Wave.zero η hr5) (Wave.zero η hr6) (Wave.zero η hr7) (Wave.zero η hr8) hx hf hj
      (Wave.zero η hS) rz h1' h2' h3').slope
    rw [p] at u
    have d := readP ha hb hlam hW hT hr5 hr6 hr7 hr8 hx.term hf.term hj.term hS
      rz.term h1'.term h2'.term h3'.term hw1 hw2 hw3
    have id := identifyP α β ll w t g₅ g₆ g₇ g₈ σ Zr n l j i ξ na nt ns nn ez eq ej el eh
    rw [termP_eq _ _ _ _ _ _ _ _ _ _ E sq eid] at stP
    exact RawAP.remove co ne (hT.mul hS) rz rμ (mul_ne_zero nt ns) nz stP u d id
  · have u := (RawAP.waveH (Wave.zero η ha) (Wave.zero η hb) (Wave.zero η hlam) rW rt
      (Wave.zero η hr5) (Wave.zero η hr6) (Wave.zero η hr7) (Wave.zero η hr8) hx hf hj
      (Wave.zero η hS) rz h1' h2' h3').slope
    rw [h] at u
    have d := readH ha hb hlam hW hT hr5 hr6 hr7 hr8 hx.term hf.term hj.term hS
      rz.term h1'.term h2'.term h3'.term hw1 hw2 hw3
    have id := identifyH α β ll w t g₅ g₆ g₇ g₈ σ Zr n l j i ξ na nt ns nn ez eq ej el eh
    rw [termH_eq _ _ _ _ _ _ _ _ _ _ E eid] at stH
    exact RawAP.remove co ne ((six.mul (ha.pow 2)).mul hT) rz rh (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ na)) nt) nz stH u d id
  · have u := (RawAP.waveG (Wave.zero η ha) (Wave.zero η hb) (Wave.zero η hlam) rW rt
      (Wave.zero η hr5) (Wave.zero η hr6) (Wave.zero η hr7) (Wave.zero η hr8) hx hf hj
      (Wave.zero η hS) rz h1' h2' h3').slope
    rw [g] at u
    have d := readG ha hb hlam hW hT hr5 hr6 hr7 hr8 hx.term hf.term hj.term hS
      rz.term h1'.term h2'.term h3'.term hw1 hw2 hw3
    have id := identifyG α β ll w t g₅ g₆ g₇ g₈ σ Zr n l j i ξ na nt ns nn ez eq ej el eh
    rw [termG_eq _ _ _ _ _ _ _ _ _ _ E sq eid] at stG
    exact RawAP.remove co ne ((((two.mul hT).mul (ha.pow 2)).mul hS)) rz rb (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nt) (pow_ne_zero _ na)) ns) nz stG u d id

end QSR.Integration.Ord.AxisField.Lower.RawAP
