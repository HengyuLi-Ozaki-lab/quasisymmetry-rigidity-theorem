import Assembly131
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

noncomputable def killW1 (m : ℕ) : Bool :=
  [17,18,19,20,21,22].any (fun i => 0 < digit m i)

noncomputable def eraseW1 : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun i u _ r =>
    if killW1 i then r else .node i u r)

noncomputable def codeW1 (x : Term55) : Pack.Data :=
  let d := runCode x
  {d with p := eraseW1 d.p}

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

private theorem capW1 {p : Raw} {b : ℕ} (hp : p.cap b) : (eraseW1 p).cap b := by
  induction p with
  | nil => trivial
  | node i u p ih =>
    change Raw.cap b (if killW1 i then eraseW1 p else .node i u (eraseW1 p))
    split
    · exact ih hp.2
    · exact ⟨hp.1,ih hp.2⟩

theorem erase_specW1 (dk : δ (k h) = 0) (p : Raw) :
    (eraseW1 p).meaning (symbol55 h r) = p.meaning (symbol55 h r) := by
  induction p with
  | nil => rfl
  | node i u p ih =>
    change (if killW1 i then eraseW1 p else Raw.node i u (eraseW1 p)).meaning _ = _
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

theorem code_specW1 (dk : δ (k h) = 0) (x : Term55) :
    Correct (symbol55 h r) (read55 h r x) (codeW1 x) := by
  intro ok
  obtain ⟨s,cap,e⟩ := runCode_spec h r x ok
  exact ⟨s,capW1 cap,(erase_specW1 h r dk _).trans e⟩

end QSR.Integration.Ord.AxisField.Lower
