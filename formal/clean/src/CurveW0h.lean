import GaugeW0h
import ElimW0h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 74000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {k₀ S t p q M : ℝ} {x w : K}

theorem curve0h (hk : realInclusion k₀ = k h) (nk : k₀ ≠ 0) (ns : S ≠ 0)
    (ha : m.a=S*k₀^2) (hl : m.lam=t*S)
    (hp : p*S^2-k₀^2=0) (ev : value0g h k₀=realInclusion M)
    (hU : U h=realInclusion S^2*((x+realInclusion (cut0h t))+(realInclusion t/2-1)))
    (hW : W h=realInclusion S*w) :
    x*((x+realInclusion (cut0h t))^2+w^2+realInclusion (rise0h t p))=realInclusion (M/S^6) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ns' := (map_ne_zero realInclusion).mpr ns
  have nk' := (map_ne_zero realInclusion).mpr nk
  have ha' := congrArg realInclusion ha
  have hl' := congrArg realInclusion hl
  have hp' := congrArg realInclusion hp
  simp only [map_mul,map_pow,map_zero,map_sub] at ha' hl' hp'
  have v := cubicNorm0h (realInclusion m.a) (realInclusion m.lam) (realInclusion k₀)
    (realInclusion S) (realInclusion t) (realInclusion p) x w (realInclusion (M/S^6))
    nk' ns' ha' hl' hp'
  simp only [cut0h,rise0h,map_mul,map_pow,map_zero,map_sub,map_div₀,map_ofNat]
  rw [←map_pow realInclusion S 6,←map_div₀]
  apply v
  dsimp only
  have e : realInclusion (cut0h t) = (13*realInclusion t-74)/28 := by
    simp only [cut0h,map_mul,map_pow,map_zero,map_sub,map_div₀,map_ofNat]
  rw [map_div₀,map_pow realInclusion S 6,mul_div_cancel₀ _ (pow_ne_zero _ ns'),←e,←hU,←hW]
  simp only [value0g,finiteL0g,center0g,factorG0g,factorC0g,map_sub,map_pow,map_mul,
    map_div₀,map_ofNat] at ev
  exact ev

theorem shear0h (hk : realInclusion k₀ = k h) (nk : k₀ ≠ 0)
    (ha : m.a=S*k₀^2) (hl : m.lam=t*S) (hq : q*S^2-m.a*m.b=0)
    (hU : U h=realInclusion S^2*(x+(realInclusion t/2-1)))
    (hW : W h=realInclusion S*w) :
    δ (W h) = realInclusion S^2*(realInclusion (1-q)-2*x-w^2) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ha' := congrArg realInclusion ha
  have hl' := congrArg realInclusion hl
  have hq' := congrArg realInclusion hq
  simp only [map_mul,map_pow,map_zero,map_sub] at ha' hl' hq'
  rw [map_sub,map_one]
  apply shearNorm0h (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam)
    (realInclusion k₀) _ (realInclusion t) _ _ _ _ ((map_ne_zero _).mpr nk) ha' hl' hq'
  rw [←hW,←hU,hk]
  exact shear_law h

theorem realCoords0h :
    conjugateK (U h)=U h ∧ conjugateK (W h)=W h := by
  have rk : conjugateK (k h) = k h := conjugateK_real (g:=Pivot.k m) (fun _ => rfl)
  have rj : conjugateK (j h) = j h := conjugateK_real (g:=S m) (fun _ => rfl)
  have rt : conjugateK (inc (torsion h)) = inc (torsion h) :=
    conjugateK_real (g:=Pivot.T m) (fun _ => rfl)
  simp only [U,shear h,map_mul,map_div₀,map_pow,conjugateK_constant,Complex.conj_ofReal,rk,rj,rt,and_self]

theorem conjR0h (a : ℝ) : conjugateK (realInclusion a)=realInclusion a := by
  change conjugateK (algebraMap ℂ K (a:ℂ)) = _
  rw [conjugateK_constant,Complex.conj_ofReal];rfl

theorem deltaR0h (a : ℝ) : δ (realInclusion a)=0 := δ.map_algebraMap _

end QSR.Integration.Ord.AxisField.Lower
