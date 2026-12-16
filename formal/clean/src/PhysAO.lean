import ChartAO
import CoeffPAO
import CoeffHAO
import CoeffGAO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OrderAO
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ} {z x y : K}
theorem assemble {a b lam W T r5 r6 r7 r8 S Z L J H E : K}
    {α β ll g₅ g₆ g₇ g₈ σ Zr l j i : ResidueField O}
    (co : ConstantsIn O)
    (g₀ : Tangent69 h O η)
    (hz : Reduces O z n) (nn : n≠0)
    (hx : Near O η x (-2))
    (hy : Near O η y 0)
    (dy : Near O η (η*δ y) 0)
    (sz : Near O η (η*δ z) (z*(2-z)))
    (ddz : Near O η (η*δ (η*δ z)) ((2-2*z)*(z*(2-z))))
    (rz : Near O η Z (S*T/(4*z))) (zr : Reduces O Z Zr)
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
    (rh : Reduces O (MixedAK.h0 z T W L) (MixedAK.h0 n t w l)) (rb : Reduces O (MixedAK.b0 z T W L J) (MixedAK.b0 n t w l j))
    (stP : (termP a T x S Z y (η*δ y) z (η*δ z) (η*δ (η*δ z)) +
      η*coefficientP2j a b lam W T r5 r6 r7 r8 x (y+2*x^2) (η*δ y+7*x*y+6*x^3) S Z
        (Z*(z-x)) (Z*(η*δ z-y+z*(z-x)))
        (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x)))))/η^2∈O)
    (stH : (termH a T x S Z y (η*δ y) z (η*δ z) (η*δ (η*δ z)) +
      η*coefficientH2j a b lam W T r5 r6 r7 r8 x (y+2*x^2) (η*δ y+7*x*y+6*x^3) S Z
        (Z*(z-x)) (Z*(η*δ z-y+z*(z-x)))
        (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x)))))/η^2∈O)
    (stG : (termG a T x S Z y (η*δ y) z (η*δ z) (η*δ (η*δ z)) +
      η*coefficientG2j a b lam W T r5 r6 r7 r8 x (y+2*x^2) (η*δ y+7*x*y+6*x^3) S Z
        (Z*(z-x)) (Z*(η*δ z-y+z*(z-x)))
        (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x)))))/η^2∈O)

    : Near O η (eqM2g x z E (η*δ z)/η) (mu z T W L) ∧
    Near O η (rawH x z E y (η*δ y) (η*δ z) (η*δ (η*δ z))/η) (MixedAK.h0 z T W L) ∧
    Near O η (rawG x z E y (η*δ y) (η*δ z) (η*δ (η*δ z))/η) (MixedAK.b0 z T W L J) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have hZ : z*(S*T/(4*z))*4=S*T := by
    have nz := hz.nonzero nn
    field_simp
    ring
  have two : Reduces O 2 2 := by simpa using num O 2
  have four : Reduces O 4 4 := by simpa using num O 4
  have six : Reduces O 6 6 := by simpa using num O 6
  obtain ⟨p,h,g⟩ := ShiftedAH.value a b lam W T r5 r6 r7 r8 S (S*T/(4*z)) z L J hZ sq je le
  obtain ⟨hf,hj,h1',h2',h3'⟩ := OrderAO.chart (as_member hz) hx hy dy sz ddz rz
  have rW := Near.same η (as_member hW)
  have rt := Near.same η (as_member hT)
  have rμ : Reduces O (mu z T W L) (mu n t w l) := by
    convert (((((num O 128).neg.mul hL).mul hz).sub (hT.mul (hz.add six))).add
      (hW.mul (((num O 10).mul hz).sub (num O 20)))) using 1 <;> push_cast <;> rfl
  refine ⟨?_,?_,?_⟩
  · have u := (OrderAO.coeffP (Near.same η (as_member ha)) (Near.same η (as_member hb)) (Near.same η (as_member hlam)) rW rt
      (Near.same η (as_member hr5)) (Near.same η (as_member hr6)) (Near.same η (as_member hr7)) (Near.same η (as_member hr8)) hx hf hj
      (Near.same η (as_member hS)) rz h1' h2' h3')
    rw [p] at u
    rw [termP_eq _ _ _ _ _ _ _ _ _ _ E sq eid] at stP
    exact OrderAO.remove g₀ (hT.mul hS) rz zr rμ (mul_ne_zero nt ns) nz stP u
  · have u := (OrderAO.coeffH (Near.same η (as_member ha)) (Near.same η (as_member hb)) (Near.same η (as_member hlam)) rW rt
      (Near.same η (as_member hr5)) (Near.same η (as_member hr6)) (Near.same η (as_member hr7)) (Near.same η (as_member hr8)) hx hf hj
      (Near.same η (as_member hS)) rz h1' h2' h3')
    rw [h] at u
    rw [termH_eq _ _ _ _ _ _ _ _ _ _ E eid] at stH
    exact OrderAO.remove g₀ ((six.mul (ha.pow 2)).mul hT) rz zr rh (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ na)) nt) nz stH u
  · have u := (OrderAO.coeffG (Near.same η (as_member ha)) (Near.same η (as_member hb)) (Near.same η (as_member hlam)) rW rt
      (Near.same η (as_member hr5)) (Near.same η (as_member hr6)) (Near.same η (as_member hr7)) (Near.same η (as_member hr8)) hx hf hj
      (Near.same η (as_member hS)) rz h1' h2' h3')
    rw [g] at u
    rw [termG_eq _ _ _ _ _ _ _ _ _ _ E sq eid] at stG
    exact OrderAO.remove g₀ ((((two.mul hT).mul (ha.pow 2)).mul hS)) rz zr rb (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nt) (pow_ne_zero _ na)) ns) nz stG u

end QSR.Integration.Ord.AxisField.Lower.OrderAO
