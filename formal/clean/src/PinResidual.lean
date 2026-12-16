import PinFastContractA
import PinFastContractB
import PinFastContractC
import PinFastContractE
noncomputable section
namespace QSR.PinCert

/-- Numerators of the specified Laurent coefficients of degree four
and five. All denominators in PinTerms are nonzero monomials on c,M>0. -/
def Laurent (c M t : ℝ) (v : Free) : Prop :=
  num0 c M t v = 0 ∧ num1 c M t v = 0 ∧ num2 c M t v = 0 ∧
  num3 c M t v = 0 ∧ num4 c M t v = 0 ∧ num5 c M t v = 0 ∧
  num6 c M t v = 0 ∧ num7 c M t v = 0 ∧ num8 c M t v = 0 ∧
  num9 c M t v = 0 ∧ num10 c M t v = 0 ∧ num11 c M t v = 0

theorem reduced {c M t : ℝ} {v : Free} (hc : 0 < c)
    (eq : Laurent c M t v) : FourScalars c M t := by
  obtain ⟨a,b,d,e,f,g,i,j,k,l,n,p⟩ := eq
  have za := contractA c M t v
  have zb := contractB c M t v
  have zc := contractC c M t v
  have ze := contractE c M t v
  simp only [a,b,d,e,f,g,i,j,k,l,n,p,mul_zero,add_zero] at za zb zc ze
  exact ⟨(mul_eq_zero.mp za.symm).resolve_left (by positivity),
    (mul_eq_zero.mp zb.symm).resolve_left (by positivity),
    (mul_eq_zero.mp zc.symm).resolve_left (by positivity),
    (mul_eq_zero.mp ze.symm).resolve_left (by positivity)⟩

theorem no_modes {c M t : ℝ} {v : Free} (hc : 0 < c) (hm : 2*c < M)
    (eq : Laurent c M t v) : False := by
  have hp : 0 < M := by linarith
  have e := normalized_system hc hp (reduced hc eq)
  have lo : 0 < 1-4*c^2/M^2 := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (sub_pos.mpr hm) (show 0 < M + 2*c by positivity)]
  exact no_common lo (sub_lt_self 1 (by positivity)) (by positivity) e

end QSR.PinCert

namespace QSR.Integration
open QSR.Target QSR.LocalJet Set

def PinneyLaurent : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p Ψ u →
    ∀ (m : Mark Ω B Ψ) (r : Remaining), Ready u m → m.Sections u p r → m.CorrectRows r →
    Pivot.PinneyCase m →
    ∃ v : PinCert.Free, PinCert.Laurent (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) v

theorem pinneyScalars_of_laurent (pr : PinneyLaurent) : PinneyScalars := by
  intro Ω B p Ψ u ho he hq m r ready sec rows pin
  obtain ⟨v,eq⟩ := pr Ω B p Ψ u ho he hq m r ready sec rows pin
  obtain ⟨hc,hm⟩ := pin.signs
  have hp : 0 < Pivot.M m := by linarith
  exact ⟨Pivot.t₀ m * Pivot.M m / Pivot.c m,PinCert.normalized_system hc hp (PinCert.reduced hc eq)⟩

theorem pinneyProjection_of_laurent (pr : PinneyLaurent) : PinneyProjection :=
  pinneyProjection_of_scalars (pinneyScalars_of_laurent pr)

end QSR.Integration
