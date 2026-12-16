import RiccatiSta
import Fit0aa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Delay
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 880000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y
open Strong0aa StationaryStrong
variable {e : K} {σ : ℕ → K}

theorem clean (g : ClockW0j h O e 1) {y : K} (i : y∈intrinsic h)
    {v : ResidueField O} (rz : Reduces O (e*δ y) v) : v=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  by_cases iy : y∈O
  · exact rz.unique (g.still _ i iy)
  have n : y≠0 := by intro z;exact iy (z ▸ O.zero_mem)
  have s : Reduces O y⁻¹ 0 := (small_iff (inv_ne_zero n)).mpr (by rwa [inv_inv])
  have z : Reduces O (e*δ y⁻¹/y⁻¹) 0 := by
    convert (smulW1f s (as_member rz)).neg using 1
    · rw [Derivation.leibniz_inv,smul_eq_mul]
      field_simp
      ring
    · rw [neg_zero]
  exact False.elim (nonzeroIW1i (g.strict _ (inv_mem i) (inv_ne_zero n) s _ z) neg_zero)

theorem rawjet (h : Ready u m) (nx : X h≠0) :
    δ (bend h)=X h*(2*bend h+8*corr h) ∧
    δ (corr h)=X h*(dx2 h (X h)⁻¹-2*corr h) ∧
    δ (dx2 h (X h)⁻¹)=X h*(dx3 h (X h)⁻¹-6*corr h-dx2 h (X h)⁻¹)-
        (X h)⁻¹*corr h*dx2 h (X h)⁻¹ ∧
    δ (δ (torque h)/(X h)⁻¹)=X h*(δ (torque h)/(X h)⁻¹+δ (δ (torque h)))+
        (X h)⁻¹*corr h*(δ (torque h)/(X h)⁻¹) := by
  have dk : δ (k h)=X h*k h := (div_mul_cancel₀ _ (inc_ne (curvature_nonzero h))).symm
  refine ⟨?_,?_,?_,?_⟩
  · unfold bend corr
    simp only [map_add,Derivation.leibniz,smul_eq_mul,d₂ 4,dsq,dk]
    ring
  · unfold corr dx2
    rw [map_sub,dsq]
    field_simp
    ring
  · unfold dx2 dx3 corr
    simp only [Derivation.leibniz_inv,map_sub,Derivation.leibniz,smul_eq_mul,d₂ 2,
      Derivation.leibniz_pow,nsmul_eq_mul,Nat.cast_ofNat,show 3-1=2 by decide]
    field_simp
    ring
  · unfold corr
    rw [div_inv_eq_mul,Derivation.leibniz,smul_eq_mul]
    field_simp
    ring

theorem wt {g : MovingW0j h O (X h)⁻¹ 1} {w : ResidueField O} (rw : Reduces O (W h) w)
    (it : torque h∈O) :
    Reduces O (δ (W h)) (-(putConstant g.co (m.a:ℂ)*putConstant g.co (m.b:ℂ))-w^2) := by
  have s : Reduces O (δ (W h)+q68 h+W h^2) 0 := by
    have n := inc_ne (curvature_nonzero h)
    have u := prod (regular g.co m.a) (regular g.co m.lam)
    have z := as_member g.st
    have b := prod (regular g.co m.a) it
    convert smulW1f g.st (dif
      (dif (prod u z) (prod (pwr (n:=2) (regular g.co m.a)) (pwr (n:=3) z)))
      (prod (numeral g.co 2) (prod b z))) using 1
    have l : δ (W h)+q68 h+W h^2=
        realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
        2*(realInclusion m.a*torque h/k h^2) := shear_law h
    rw [l]
    field_simp
    <;> ring
  convert (s.sub ((g.co.specialize (m.a:ℂ)).mul (g.co.specialize (m.b:ℂ)))).sub (rw.pow 2) using 1
  · change δ (W h)=_+q68 h+W h^2-q68 h-W h^2
    ring
  · rw [zero_sub]

end QSR.Integration.Ord.AxisField.Lower.Delay
