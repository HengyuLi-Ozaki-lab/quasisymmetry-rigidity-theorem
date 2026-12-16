import BodyQuad
import BodyCandidate
import CubicProfile

/-! Differentiating rational functions of the normalized conic. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet

variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem conic_frac (pin : Pivot.PinneyCase m) (s : ℝ) (w : ℝ) (k : ℕ)
    {P Q : ℝ → ℝ} {a b : ℝ}
    (hp : HasDerivAt P a (Pivot.X m s)) (hq : HasDerivAt Q b (Pivot.X m s)) :
    let u := Pivot.X m s
    let v := Pivot.Y m s
    let M := Pivot.M m
    let L := M*u-u^2-(Pivot.c m)^2
    HasDerivAt (fun z => (P (Pivot.X m z)+Pivot.Y m z*Q (Pivot.X m z))/(Pivot.X m z)^k/w)
      ((u*(2*v*a+(M-2*u)*Q u+2*L*b)-2*(k:ℝ)*(v*P u+L*Q u))/u^(k+1)/w) s := by
  obtain ⟨hx,hu,hv,law,_⟩ := pin.laws s
  have hn := hx.ne'
  have step := ((hp.comp s hu).add (hv.mul (hq.comp s hu))).div (hu.pow k)
    (pow_ne_zero k hn)
  dsimp only
  apply (step.div_const w).congr_deriv
  simp only [Function.comp_apply,← law]
  congr 1
  cases k with
  | zero =>
    norm_num
    field_simp
    ring
  | succ j =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    field_simp
    ring

end QSR.Integration.Ord.Lead.Perm.Body
