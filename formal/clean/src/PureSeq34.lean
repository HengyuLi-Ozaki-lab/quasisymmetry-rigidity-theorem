import Profiles34
import Binormal34

/-! The pure quadratic binormal slot contains the first radial derivative.
It disappears from every positive derivative symbol by the measured R row. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2200000
attribute [local instance] axisModule subModuleSelf subModuleBase

private theorem radial_scale {F : Type} [Field F] [CharZero F] {a k : F} (ha : a ≠ 0)
    (hk : k ≠ 0) (p q x y : F) :
    p*x+q*y = a/(4*k^4)*(2*(k^3*p/2*(4*k/a*x)+q*(2*k^4/a*y))) := by
  field_simp (config := {maxDischargeDepth := 40})
  ring

private theorem pure_scale {F : Type} [Field F] [CharZero F] {k : F} (hk : k ≠ 0)
    (a j X Z s : F) :
    let A := a/(8*k^5)
    let c := j*k^2
    (a/(4*k^4)*s + A*(-2*k^2*(c*X+Z))/k + k*j*(A*(2*k^2*(c*Z-X))))/(2*k) =
      A*((c^2-1)*Z-2*c*X+s) := by
  dsimp only
  field_simp (config := {maxDischargeDepth := 40})
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem pure_seq (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (u1 : f.Seq 0 ((q h r).u 1 ()) (QU1 h r))
    (v0 : f.Seq 0 ((q h r).v 0 ()) (QV0 h r)) :
    f.Seq 0 ((q h r).h ()) (QH h r f) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have a : (fr h r).a ∈ L h 0 := (L h 0).algebraMap_mem (m.a:ℂ)
  have a0 : (fr h r).a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have two : (2:K) ∈ L h 0 := by simpa using (L h 0).natCast_mem 2
  have four : (4:K) ∈ L h 0 := by simpa using (L h 0).natCast_mem 4
  obtain ⟨km,jm⟩ : k h ∈ L h 0 ∧ j h ∈ L h 0 := pair_mem δ (k h) (j h) (le_refl 0)
  have hk := (coeff h r).hk
  have step := layers_mono δ (k h) (j h) (show 0 ≤ 1 by decide)
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have dl := (measured_fourth h r f rows mf).2.2
  let C := (fr h r).a/(4*k h^4)
  have hc : C ∈ L h 0 := div_mem a (mul_mem four (pow_mem km 4))
  have sr := Fiber.Seq.scale ds dl hc (Fiber.Seq.radial f ds dl)
  have terms := ((sr.add (u1.div ds dl km)).add (Fiber.Seq.scale ds dl (mul_mem km jm) v0)).div
    ds dl (mul_mem two km)
  have formula := terms.congr (Y:=QH h r f)
    (fun n => pure_scale hk (fr h r).a (j h) (Xlead h r (n+1)) (Ylead h r (n+1))
      (if n = 0 then f.s else 0))
  apply formula.transport ds dl
  obtain ⟨hx,hy⟩ := measured_slopes h r f rows mf
  have hs := (f.radial_first hx hy).error
  have hz := (binormal_offsets h r f mf).2.2
  have he : f.p*δ (δ (k h))+f.q*δ (δ (j h)) =
      C*(2*(f.x*Xlead h r 1 + f.y*Ylead h r 1)) :=
    radial_scale a0 hk f.p f.q _ _
  rw [he] at hz
  have w := ((Fiber.W.base hz).sub (Fiber.W.left (step hc) hs)).div (step (mul_mem two km))
  convert w using 1
  have nk : 2*k h ≠ 0 := mul_ne_zero two_ne_zero hk
  rw [eq_div_iff nk,sub_mul,div_mul_cancel₀ _ nk]

  ring

end QSR.Integration.Ord.AxisField.Third
