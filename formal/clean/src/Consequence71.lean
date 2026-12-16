import Low71
import CheckP71
import CheckA71
import CheckH71
import CheckFactors71
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : W h ∈ O) (hu : U h ∈ O)
    {ρ : K} (sr : Reduces O ρ 0) (eq : η = (k h)⁻¹^2 * ρ)

include co st g hw hu sr eq in
theorem consequence71 (rows : FieldRows h r)
    (cg : check71 true 10 6 (runCode (.sub originalG59 principalG71)) = true)
    (cc : check71 true 16 9 (runCode (.sub combo71 target71)) = true) :
    Reduces O ((k h)⁻¹^16 * ρ^9 * read55 h r target71) 0 := by
  have hp : read55 h r originalP59 = 0 := rowP_zero h r rows
  have ha : read55 h r (.der originalP59) = 0 := by
    change δ (read55 h r originalP59) = 0
    rw [hp,map_zero]
  have hg : read55 h r originalG59 = 0 := by
    change read55 h r g57 / (3*(realInclusion m.a)^2*(k h)^8) = 0
    rw [g57_vanish h r rows,zero_div]
  have move {n j : ℕ} {x y : Term55} (cert : check71 true n j (runCode (.sub x y)) = true)
      (z : read55 h r x = 0) : Budget71 O (k h)⁻¹ ρ true n j (read55 h r y) :=
    Budget71.cancel (a:=read55 h r x) (budget71 h r co st g hw hu sr eq cert) z
  have pu := budget71 h r co st g hw hu sr eq budgetU71
  have pc := budget71 h r co st g hw hu sr eq budgetC71
  have pd := budget71 h r co st g hw hu sr eq budgetD71
  have py := budget71 h r co st g hw hu sr eq budgetY71
  have pu2 : Budget71 O (k h)⁻¹ ρ false 4 2 (read55 h r u71 ^ 2) := by
    rw [pow_two]; exact pu.mul pu
  have pu3 : Budget71 O (k h)⁻¹ ρ false 6 3 (read55 h r u71 ^ 3) := by
    rw [pow_succ]; exact pu2.mul pu
  have lift {z : K} (a : Budget71 O (k h)⁻¹ ρ true 16 8 z) :
      Budget71 O (k h)⁻¹ ρ true 16 9 z := by
    have b := a.strict.mul sr
    rw [zero_mul,show (k h)⁻¹^16 * ρ^8 * z * ρ = (k h)⁻¹^16 * ρ^9 * z by ring] at b
    exact ⟨_,b,fun _ => rfl⟩
  have r1 : Budget71 O (k h)⁻¹ ρ true 16 9 (read55 h r combo71) :=
    ((pu3.mul (move cg hg)).add (lift ((pc.mul pu2).mul (move lowH71 (hstar_read h r rows))))).sub
      ((pd.mul (move lowA71 ha)).add (py.mul (move lowP71 hp)))
  have r2 : Budget71 O (k h)⁻¹ ρ true 16 9 (read55 h r combo71-read55 h r target71) :=
    budget71 h r co st g hw hu sr eq cc
  have fin := r1.sub r2
  rw [sub_sub_cancel] at fin
  exact fin.strict

end QSR.Integration.Ord.AxisField.Lower
