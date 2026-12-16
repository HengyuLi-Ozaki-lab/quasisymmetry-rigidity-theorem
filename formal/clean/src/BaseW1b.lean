import AssemblyW1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

noncomputable def killW1b (m : ℕ) : Bool :=
  [23,24,25,26,27,28].any (fun i => 0 < digit m i)

noncomputable def eraseW1b : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun i u _ r =>
    if killW1b i then r else .node i u r)

noncomputable def codeW1b (x : Term55) : Pack.Data :=
  let d := runCode x
  {d with p := eraseW1b d.p}

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

private theorem capW1b {p : Raw} {b : ℕ} (hp : p.cap b) : (eraseW1b p).cap b := by
  induction p with
  | nil => trivial
  | node i u p ih =>
    change Raw.cap b (if killW1b i then eraseW1b p else .node i u (eraseW1b p))
    split
    · exact ih hp.2
    · exact ⟨hp.1,ih hp.2⟩

theorem erase_specW1b (dk : δ (j h) = 0) (p : Raw) :
    (eraseW1b p).meaning (symbol55 h r) = p.meaning (symbol55 h r) := by
  induction p with
  | nil => rfl
  | node i u p ih =>
    change (if killW1b i then eraseW1b p else Raw.node i u (eraseW1b p)).meaning _ = _
    split
    · rename_i hit
      obtain ⟨j,hj,e⟩ := List.any_eq_true.mp hit
      have pos : 0 < digit i j := of_decide_eq_true e
      have van : symbol55 h r j = 0 ∧ j ∈ Finset.range 36 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;>
          constructor <;> first | decide | simp [symbol55,Function.iterate_succ_apply',dk]
      have z : Pack.value (symbol55 h r) i = 0 :=
        Finset.prod_eq_zero van.2 (by rw [van.1,zero_pow pos.ne'])
      rw [Raw.mn,z,mul_zero,zero_add,ih]
    · rw [Raw.mn,Raw.mn,ih]

theorem code_specW1b (dk : δ (j h) = 0) (x : Term55) :
    Correct (symbol55 h r) (read55 h r x) (codeW1b x) := by
  intro ok
  obtain ⟨s,cap,e⟩ := runCode_spec h r x ok
  exact ⟨s,capW1b cap,(erase_specW1b h r dk _).trans e⟩

end QSR.Integration.Ord.AxisField.Lower
