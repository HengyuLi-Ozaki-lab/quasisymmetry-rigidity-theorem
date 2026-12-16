import LocalGa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TraceGa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r Time0t
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

theorem speed_formula (h : Ready u m) :
    traceTerm h = k h^2 * (speed h * W h) := by
  unfold traceTerm speed mass
  ring

theorem read_trace (out : mass h∉O) (se : Reduces O (speed h) 0)
    (still : Still75 h O (speed h)) {c : ResidueField O} (t : Reduces O (traceTerm h) c) :
    Reduces O (traceTerm h/mass h) 0 ∧
    Reduces O (traceTerm h-2*mass h*δ (traceTerm h)/δ (mass h)) c := by
  have ny : mass h ≠ 0 := fun z => out (z.symm ▸ O.zero_mem)
  have nm := mass_mem h
  have tm : traceTerm h ∈ intrinsic h := div_mem (pow_mem nm 2) (intrinsic_stable h _ nm)
  have td := still _ tm (as_member t)
  have two : Reduces O 2 2 := by simpa only [one_add_one_eq_two] using (Reduces.one O).add (Reduces.one O)
  constructor
  · rw [show traceTerm h/mass h = speed h by
      unfold traceTerm speed
      rw [div_right_comm, pow_two, mul_div_cancel_right₀ _ ny]]
    exact se
  · rw [show 2*mass h*δ (traceTerm h)/δ (mass h)=2*(speed h*δ (traceTerm h)) by unfold speed;ring]
    simpa only [mul_zero,sub_zero] using t.sub (two.mul td)

theorem finite_trace {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (out : mass h ∉ O) {κ : ResidueField O} (ik : Reduces O (k h) κ) :
    ∃ b : ResidueField O, Reduces O (speed h * W h) b ∧
    Reduces O (traceTerm h) (κ^2*b) ∧ Reduces O (traceTerm h/mass h) 0 ∧
    Reduces O (traceTerm h-2*mass h*δ (traceTerm h)/δ (mass h)) (κ^2*b) := by
  obtain ⟨ne,se,lg,still⟩ := local_clock gen rank r rows co out (as_member ik)
  have bound := finite_ratio r rows co out (as_member ik) ne lg
  obtain ⟨b,hb⟩ : ∃ b, Reduces O (speed h * W h) b := ⟨_,Reduces.self (O:=O) ⟨_,bound⟩⟩
  have t := (ik.pow 2).mul hb
  rw [←speed_formula] at t
  exact ⟨b,hb,t,read_trace out se still t⟩

end QSR.Integration.Ord.AxisField.Lower.TraceGa
