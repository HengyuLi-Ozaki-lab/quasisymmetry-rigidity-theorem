import SlopeAK
import NormalAK
import JetsAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}


variable {F : Type} [_root_.Field F]
noncomputable def rawH (p n e q Q M U : F) := 2*eqQ2g p n e q Q-md p n e q M U-(n+4)*eqM2g p n e M
noncomputable def rawG (p n e q Q M U : F) :=
  -6*eqB2g p n e q+(12*(q+2*p^2)+78*p-122)*eqM2g p n e M+
    (6*p+52)*(md p n e q M U+(n-p+2)*eqM2g p n e M-2*eqQ2g p n e q Q)+(6*n+56)*eqQ2g p n e q Q

theorem assemble {a b lam W T r5 r6 r7 r8 S Z L J H E : K}
    {α β ll g₅ g₆ g₇ g₈ σ Zr l j i : ResidueField O}
    (co : ConstantsIn O)
    (sr : Reduces O r 0) (nr : r≠0) (ne : η≠0) (sm : Reduces O (η/r) 0)
    (hz : Reduces O z n) (nn : n≠0)
    (hx : Wave O r x (-2) (-2) (-6*n))
    (hy : Wave O r y 0 0 (-12*n))
    (dy : Wave O r (η*δ y) 0 0 (-24*n))
    (sz : Wave O r (η*δ z) (z*(2-z)) (n*(2-n)) (-2*n^2))
    (ddz : Wave O r (η*δ (η*δ z)) ((2-2*z)*(z*(2-z))) ((2-2*n)*(n*(2-n))) (6*n^2*(n-2)))
    (rz : Wave O r Z (S*T/(4*z)) Zr (-n*Zr))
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
    (rh : Reduces O (h0 z T W L) (h0 n t w l)) (rb : Reduces O (b0 z T W L J) (b0 n t w l j))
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

    : Wave O r (eqM2g x z E (η*δ z)/η) (mu z T W L) (mu n t w l) (mx n t w l) ∧
    Wave O r (rawH x z E y (η*δ y) (η*δ z) (η*δ (η*δ z))/η) (h0 z T W L) (h0 n t w l) (h1 n t w l) ∧
    Wave O r (rawG x z E y (η*δ y) (η*δ z) (η*δ (η*δ z))/η) (b0 z T W L J) (b0 n t w l j) (b1 n t w l j i) := by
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
  obtain ⟨p',h',g'⟩ := change α β ll w t g₅ g₆ g₇ g₈ σ Zr n l j i ez eq ej el eh
  obtain ⟨hf,hj,h1',h2',h3'⟩ := chart hz hx hy dy sz ddz rz
  have rW := Wave.zero r hW
  have rt := Wave.zero r hT
  have rn := Wave.zero r hz
  have rl := Wave.zero r hL
  have rj := Wave.zero r hJ
  have rμ : Reduces O (mu z T W L) (mu n t w l) := by
    convert (((((num O 128).neg.mul hL).mul hz).sub (hT.mul (hz.add six))).add
      (hW.mul (((num O 10).mul hz).sub (num O 20)))) using 1 <;> push_cast <;> rfl
  refine ⟨?_,?_,?_⟩
  · have u := (waveP (Wave.zero r ha) (Wave.zero r hb) (Wave.zero r hlam) rW rt
      (Wave.zero r hr5) (Wave.zero r hr6) (Wave.zero r hr7) (Wave.zero r hr8) hx hf hj
      (Wave.zero r hS) rz h1' h2' h3').slope
    rw [p,p'] at u
    rw [termP_eq _ _ _ _ _ _ _ _ _ _ E sq eid] at stP
    exact remove sr nr ne sm (hT.mul hS) rz rμ (mul_ne_zero nt ns) nz stP u
  · have u := (waveH (Wave.zero r ha) (Wave.zero r hb) (Wave.zero r hlam) rW rt
      (Wave.zero r hr5) (Wave.zero r hr6) (Wave.zero r hr7) (Wave.zero r hr8) hx hf hj
      (Wave.zero r hS) rz h1' h2' h3').slope
    rw [h,h'] at u
    rw [termH_eq _ _ _ _ _ _ _ _ _ _ E eid] at stH
    exact remove sr nr ne sm ((six.mul (ha.pow 2)).mul hT) rz rh (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ na)) nt) nz stH u
  · have u := (waveG (Wave.zero r ha) (Wave.zero r hb) (Wave.zero r hlam) rW rt
      (Wave.zero r hr5) (Wave.zero r hr6) (Wave.zero r hr7) (Wave.zero r hr8) hx hf hj
      (Wave.zero r hS) rz h1' h2' h3').slope
    rw [g,g'] at u
    rw [termG_eq _ _ _ _ _ _ _ _ _ _ E sq eid] at stG
    exact remove sr nr ne sm ((((two.mul hT).mul (ha.pow 2)).mul hS)) rz rb (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) nt) (pow_ne_zero _ na)) ns) nz stG u
end QSR.Integration.Ord.AxisField.Lower.MixedAK
