import DefsAU
import ChartAU
import RemoveAU
import AssembleAP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAU
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK RawAP

theorem assemble {a b lam W T r5 r6 r7 r8 S Z L J H E z x y w1 w2 w3 ρ : K}
    {α β ll g₅ g₆ g₇ g₈ σ Zr ξ aa bb md₂ q₂ g9 g10 g11 g12 g13 g14 g15 g16 l j i : ResidueField O}
    (co : ConstantsIn O)
    (ne : η≠0)
    (hz : Reduces O z n) (nn : n≠0)
    (re : Reduces O η 0) (rρ : Reduces O ρ ξ) (e : E=4*z+η*(4*z^2*ρ))
    (wx : Wave O η x (-2) (-2) (ax n t w l j-6*n*ξ))
    (wy : Wave O η y 0 0 (ay n t w l j-12*n*ξ))
    (dwy : Wave O η (η*δ y) 0 0 (qxAP n t (ax n t w l j-6*n*ξ) (ay n t w l j-12*n*ξ)))
    (wz : Wave O η (η*δ z) (z*(2-z)) (n*(2-n)) (mxAP n t w l ξ))
    (dwz : Wave O η (η*δ (η*δ z)) ((2-2*z)*(z*(2-z))) ((2-2*n)*(n*(2-n))) (uxAP n t w l ξ))
    (wr : Wave O η Z (S*T/(4*z)) Zr (-n*ξ*Zr))
    (daa : Reduces O ((x+2-η*(ax z T W L J-6*z*ρ))/η^2) aa)
    (dbb : Reduces O ((y-η*(ay z T W L J-12*z*ρ))/η^2) bb)
    (dmd : Reduces O ((md x z E y (η*δ z) (η*δ (η*δ z))/η-dm z T W L)/η) md₂)
    (dqq : Reduces O ((eqQ2g x z E y (η*δ y)/η-qu z T)/η) q₂)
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

    (hw1 : Wave O η w1 (S/T-W^2-a*b) (σ/t-w^2-α*β) ((Zr-σ*w)/t))
    (hw2 : Wave O η w2 (-4*S/T) (-4*σ/t) ((ax n t w l j-6*n*ξ)*σ/t+σ/4+2*w*(w^2+α*β)))
    (hw3 : Wave O η w3 (24*S/T) (24*σ/t) (((ay n t w l j-12*n*ξ)-14*(ax n t w l j-6*n*ξ))*σ/t))
    (rrP : Reduces O ((eqM2g x z E (η*δ z)/η-mu z T W L)/η) (RawAP.resP n t w ξ l j i (α*β) (constC α β ll g₆ g₇ g₈ w) (constD α β σ ll g₆ g₇ g₈ w)))
    (rrH : Reduces O ((rawH x z E y (η*δ y) (η*δ z) (η*δ (η*δ z))/η-MixedAK.h0 z T W L)/η) (RawAP.resH n t w ξ l j i (α*β) (constC α β ll g₆ g₇ g₈ w) (constD α β σ ll g₆ g₇ g₈ w)))
    (rrG : Reduces O ((rawG x z E y (η*δ y) (η*δ z) (η*δ (η*δ z))/η-MixedAK.b0 z T W L J)/η) (RawAP.resG n t w ξ l j i (α*β) (constC α β ll g₆ g₇ g₈ w) (constD α β σ ll g₆ g₇ g₈ w)))
    (stP : Reduces O ((2*(termP a T x S Z y (η*δ y) z (η*δ z) (η*δ (η*δ z)) +
      η*coefficientP2j a b lam W T r5 r6 r7 r8 x (y+2*x^2) (η*δ y+7*x*y+6*x^3) S Z
        (Z*(z-x)) (Z*(η*δ z-y+z*(z-x)))
        (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x))))) +
      η^2*thirdP2l a b lam W T r5 r6 r7 r8 x (y+2*x^2) (η*δ y+7*x*y+6*x^3) S Z
        (Z*(z-x)) (Z*(η*δ z-y+z*(z-x)))
        (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x)))) w1 w2 w3)/η^3)
      (-FourthAT.fourthP α β ll w t g₅ g₆ g₇ g₈ (-2) 8 (-48) σ Zr (Zr*(n+2)) (4*n*Zr) 0
        (σ/t-w^2-α*β) (-4*σ/t) (24*σ/t) g9 g10 g11 g12 g13 g14 g15 g16/t))
    (stH : Reduces O ((2*(termH a T x S Z y (η*δ y) z (η*δ z) (η*δ (η*δ z)) +
      η*coefficientH2j a b lam W T r5 r6 r7 r8 x (y+2*x^2) (η*δ y+7*x*y+6*x^3) S Z
        (Z*(z-x)) (Z*(η*δ z-y+z*(z-x)))
        (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x))))) +
      η^2*thirdH2l a b lam W T r5 r6 r7 r8 x (y+2*x^2) (η*δ y+7*x*y+6*x^3) S Z
        (Z*(z-x)) (Z*(η*δ z-y+z*(z-x)))
        (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x)))) w1 w2 w3)/η^3)
      (-FourthAT.fourthH α β ll w t g₅ g₆ g₇ g₈ (-2) 8 (-48) σ Zr (Zr*(n+2)) (4*n*Zr) 0
        (σ/t-w^2-α*β) (-4*σ/t) (24*σ/t) g9 g10 g11 g12 g13 g14 g15 g16/t))
    (stG : Reduces O ((2*(termG a T x S Z y (η*δ y) z (η*δ z) (η*δ (η*δ z)) +
      η*coefficientG2j a b lam W T r5 r6 r7 r8 x (y+2*x^2) (η*δ y+7*x*y+6*x^3) S Z
        (Z*(z-x)) (Z*(η*δ z-y+z*(z-x)))
        (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x))))) +
      η^2*thirdG2l a b lam W T r5 r6 r7 r8 x (y+2*x^2) (η*δ y+7*x*y+6*x^3) S Z
        (Z*(z-x)) (Z*(η*δ z-y+z*(z-x)))
        (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x)))) w1 w2 w3)/η^3)
      (-FourthAT.fourthG α β ll w t g₅ g₆ g₇ g₈ (-2) 8 (-48) σ Zr (Zr*(n+2)) (4*n*Zr) 0
        (σ/t-w^2-α*β) (-4*σ/t) (24*σ/t) g9 g10 g11 g12 g13 g14 g15 g16/t))
    : Reduces O ((eqM2g x z E (η*δ z)/η-mu z T W L-η*RawAP.resP z T W ρ L J H (a*b) (constC a b lam r6 r7 r8 W) (constD a b S lam r6 r7 r8 W))/η^2)
      (RawAU.resP α β ll w t g₅ g₆ g₇ g₈ σ g9 g10 g11 g12 g13 g14 g15 g16 n ξ l j i (α*β) (constC α β ll g₆ g₇ g₈ w) (constD α β σ ll g₆ g₇ g₈ w) aa bb md₂ q₂) ∧
    Reduces O ((rawH x z E y (η*δ y) (η*δ z) (η*δ (η*δ z))/η-MixedAK.h0 z T W L-η*RawAP.resH z T W ρ L J H (a*b) (constC a b lam r6 r7 r8 W) (constD a b S lam r6 r7 r8 W))/η^2)
      (RawAU.resH α β ll w t g₅ g₆ g₇ g₈ σ g9 g10 g11 g12 g13 g14 g15 g16 n ξ l j i (α*β) (constC α β ll g₆ g₇ g₈ w) (constD α β σ ll g₆ g₇ g₈ w) aa bb md₂ q₂) ∧
    Reduces O ((rawG x z E y (η*δ y) (η*δ z) (η*δ (η*δ z))/η-MixedAK.b0 z T W L J-η*RawAP.resG z T W ρ L J H (a*b) (constC a b lam r6 r7 r8 W) (constD a b S lam r6 r7 r8 W))/η^2)
      (RawAU.resG α β ll w t g₅ g₆ g₇ g₈ σ g9 g10 g11 g12 g13 g14 g15 g16 n ξ l j i (α*β) (constC α β ll g₆ g₇ g₈ w) (constD α β σ ll g₆ g₇ g₈ w) aa bb md₂ q₂) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have hZ : z*(S*T/(4*z))*4=S*T := by
    have nz := hz.nonzero nn
    field_simp
    ring
  have two : Reduces O 2 2 := by simpa using num O 2
  have four : Reduces O 4 4 := by simpa using num O 4
  have six : Reduces O 6 6 := by simpa using num O 6
  have ez : n*Zr*4=σ*t := (hz.mul wr.base|>.mul four).unique (by rw [hZ];exact hS.mul hT)
  have zq : Zr=σ*t/(4*n) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) nn)]
    linear_combination ez
  subst Zr
  have hx := RawAU.lift (x₁:=(ax z T W L J-6*z*ρ)) (v₂:=aa) ne re wx (by rw [sub_neg_eq_add];exact daa)
  have hy := RawAU.lift (x₁:=(ay z T W L J-12*z*ρ)) (v₂:=bb) ne re wy (by rw [sub_zero];exact dbb)
  have rz := RawAU.z_wave ne hz nn rρ wr e eid
  obtain ⟨sz,dy,ddz⟩ := RawAU.derive co ne re hz rρ e hx hy wz dwz dwy rrP dqq dmd
  obtain ⟨p,h,g⟩ := ShiftedAH.value a b lam W T r5 r6 r7 r8 S (S*T/(4*z)) z L J hZ sq je le
  obtain ⟨hf,hj,h1',h2',h3'⟩ := RawAU.chart hz hx hy dy sz ddz rz
  have rμ : Reduces O (mu z T W L) (mu n t w l) := by
    convert (((((num O 128).neg.mul hL).mul hz).sub (hT.mul (hz.add six))).add
      (hW.mul (((num O 10).mul hz).sub (num O 20)))) using 1
  refine ⟨?_,?_,?_⟩
  · have a1 := (forceP (Wave2.zero η ha) (Wave2.zero η hb) (Wave2.zero η hlam)
      (Wave2.zero η hW) (Wave2.zero η hT) (Wave2.zero η hr5) (Wave2.zero η hr6) (Wave2.zero η hr7)
      (Wave2.zero η hr8) hx hf hj (Wave2.zero η hS) rz h1' h2' h3').sec
    rw [p] at a1
    have a2 := (tailP (Wave.zero η ha) (Wave.zero η hb) (Wave.zero η hlam)
      (Wave.zero η hW) (Wave.zero η hT) (Wave.zero η hr5) (Wave.zero η hr6) (Wave.zero η hr7)
      (Wave.zero η hr8) hx.first hf.first hj.first (Wave.zero η hS) rz.first h1'.first h2'.first
      h3'.first hw1 hw2 hw3).slope
    have id := RawAP.identifyP a b lam W T r5 r6 r7 r8 S (S*T/(4*z)) z L J H ρ
      (ha.nonzero na) (hT.nonzero nt) (hS.nonzero ns) (hz.nonzero nn) hZ sq je le he
    rw [termP_eq _ _ _ _ _ _ _ _ _ _ E sq eid] at stP
    exact RawAU.remove co ne (hT.mul hS) (mul_ne_zero nt ns) nz rz rμ rrP a1 a2 id stP
  · have a1 := (forceH (Wave2.zero η ha) (Wave2.zero η hb) (Wave2.zero η hlam)
      (Wave2.zero η hW) (Wave2.zero η hT) (Wave2.zero η hr5) (Wave2.zero η hr6) (Wave2.zero η hr7)
      (Wave2.zero η hr8) hx hf hj (Wave2.zero η hS) rz h1' h2' h3').sec
    rw [h] at a1
    have a2 := (tailH (Wave.zero η ha) (Wave.zero η hb) (Wave.zero η hlam)
      (Wave.zero η hW) (Wave.zero η hT) (Wave.zero η hr5) (Wave.zero η hr6) (Wave.zero η hr7)
      (Wave.zero η hr8) hx.first hf.first hj.first (Wave.zero η hS) rz.first h1'.first h2'.first
      h3'.first hw1 hw2 hw3).slope
    have id := RawAP.identifyH a b lam W T r5 r6 r7 r8 S (S*T/(4*z)) z L J H ρ
      (ha.nonzero na) (hT.nonzero nt) (hS.nonzero ns) (hz.nonzero nn) hZ sq je le he
    rw [termH_eq _ _ _ _ _ _ _ _ _ _ E eid] at stH
    exact RawAU.remove co ne ((six.mul (ha.pow 2)).mul hT) (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ na)) nt) nz rz rh rrH a1 a2 id stH
  · have a1 := (forceG (Wave2.zero η ha) (Wave2.zero η hb) (Wave2.zero η hlam)
      (Wave2.zero η hW) (Wave2.zero η hT) (Wave2.zero η hr5) (Wave2.zero η hr6) (Wave2.zero η hr7)
      (Wave2.zero η hr8) hx hf hj (Wave2.zero η hS) rz h1' h2' h3').sec
    rw [g] at a1
    have a2 := (tailG (Wave.zero η ha) (Wave.zero η hb) (Wave.zero η hlam)
      (Wave.zero η hW) (Wave.zero η hT) (Wave.zero η hr5) (Wave.zero η hr6) (Wave.zero η hr7)
      (Wave.zero η hr8) hx.first hf.first hj.first (Wave.zero η hS) rz.first h1'.first h2'.first
      h3'.first hw1 hw2 hw3).slope
    have id := RawAP.identifyG a b lam W T r5 r6 r7 r8 S (S*T/(4*z)) z L J H ρ
      (ha.nonzero na) (hT.nonzero nt) (hS.nonzero ns) (hz.nonzero nn) hZ sq je le he
    rw [termG_eq _ _ _ _ _ _ _ _ _ _ E sq eid] at stG
    exact RawAU.remove co ne ((((two.mul hT).mul (ha.pow 2)).mul hS)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nt) (pow_ne_zero _ na)) ns) nz rz rb rrG a1 a2 id stG

end QSR.Integration.Ord.AxisField.Lower.RawAU
