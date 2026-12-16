import AssemblyW0c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

noncomputable def killW0d (m : ℕ) : Bool :=
  [17,18,19,20,21,22].any (fun i => 0 < digit m i)

noncomputable def eraseW0d : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil (fun i u _ r =>
    if killW0d i then r else .node i u r)

noncomputable def codeW0d (x : Term55) : Pack.Data :=
  let d := runCode x
  {d with p := eraseW0d d.p}

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

private theorem capW0d {p : Raw} {b : ℕ} (hp : p.cap b) : (eraseW0d p).cap b := by
  induction p with
  | nil => trivial
  | node i u p ih =>
    change Raw.cap b (if killW0d i then eraseW0d p else .node i u (eraseW0d p))
    split
    · exact ih hp.2
    · exact ⟨hp.1,ih hp.2⟩

theorem erase_specW0d (dk : δ (k h) = 0) (p : Raw) :
    (eraseW0d p).meaning (symbol55 h r) = p.meaning (symbol55 h r) := by
  induction p with
  | nil => rfl
  | node i u p ih =>
    change (if killW0d i then eraseW0d p else Raw.node i u (eraseW0d p)).meaning _ = _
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

theorem code_specW0d (dk : δ (k h) = 0) (x : Term55) :
    Correct (symbol55 h r) (read55 h r x) (codeW0d x) := by
  intro ok
  obtain ⟨s,cap,e⟩ := runCode_spec h r x ok
  exact ⟨s,capW0d cap,(erase_specW0d h r dk _).trans e⟩




noncomputable def w0d : Term55 := .mul (.atom 2) (.atom 1)
noncomputable def u0d : Term55 :=
  .div (.sub (.sub (.div (.mul (.atom 2) (.atom 4)) (.pow (.atom 0) 2))
    (.div (.pow (.atom 2) 2) (.pow (.atom 0) 4)))
    (.add (.add (.der w0d) (.mul (.atom 2) (.atom 3))) (.pow w0d 2))) (.lit 2)

noncomputable def c0W0d : Term55 := (.add (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.pow (.atom 0) 8)) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 4)) (.pow (.atom 0) 10)))
theorem m0W0d {O : ValuationSubring K} (co : ConstantsIn O) (mk : k h ∈ O) :
    read55 h r c0W0d ∈ O := by
  exact (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 16) (O.pow_mem (co _) 2)) (O.pow_mem mk 8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 8) (co _)) (co _)) (O.pow_mem mk 10)))

noncomputable def c1W0d : Term55 := (.add (.add (.add (.add (.add (.add (.mul (.mul (.neg (.lit 4)) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.mul (.mul (.lit 16) (.pow (.atom 2) 4)) (.pow (.atom 0) 4))) (.mul (.mul (.mul (.neg (.lit 16)) (.atom 4)) (.pow (.atom 2) 3)) (.pow (.atom 0) 6))) (.mul (.mul (.mul (.neg (.lit 4)) (.atom 6)) (.pow (.atom 2) 2)) (.pow (.atom 0) 10))) (.mul (.mul (.mul (.lit 28) (.atom 3)) (.pow (.atom 2) 3)) (.pow (.atom 0) 8))) (.mul (.mul (.mul (.atom 3) (.atom 4)) (.pow (.atom 2) 2)) (.pow (.atom 0) 10))) (.mul (.mul (.mul (.mul (.lit 2) (.atom 2)) (.atom 3)) (.atom 8)) (.pow (.atom 0) 10)))
theorem m1W0d {O : ValuationSubring K} (co : ConstantsIn O) (mk : k h ∈ O) :
    read55 h r c1W0d ∈ O := by
  exact (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 4)) (O.pow_mem (co _) 2)) (O.pow_mem mk 10)) (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 16) (O.pow_mem (co _) 4)) (O.pow_mem mk 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 16)) (co _)) (O.pow_mem (co _) 3)) (O.pow_mem mk 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 4)) (co _)) (O.pow_mem (co _) 2)) (O.pow_mem mk 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 28) (co _)) (O.pow_mem (co _) 3)) (O.pow_mem mk 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (co _) (co _)) (O.pow_mem (co _) 2)) (O.pow_mem mk 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 2) (co _)) (co _)) (co _)) (O.pow_mem mk 10)))

noncomputable def c2W0d : Term55 := (.mul (.mul (.mul (.neg (.lit 12)) (.atom 2)) (.atom 7)) (.pow (.atom 0) 10))
theorem m2W0d {O : ValuationSubring K} (co : ConstantsIn O) (mk : k h ∈ O) :
    read55 h r c2W0d ∈ O := by
  exact (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 12)) (co _)) (co _)) (O.pow_mem mk 10))

noncomputable def c3W0d : Term55 := (.add (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.pow (.atom 0) 8)) (.mul (.mul (.mul (.neg (.lit 20)) (.atom 2)) (.atom 4)) (.pow (.atom 0) 10)))
theorem m3W0d {O : ValuationSubring K} (co : ConstantsIn O) (mk : k h ∈ O) :
    read55 h r c3W0d ∈ O := by
  exact (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 16) (O.pow_mem (co _) 2)) (O.pow_mem mk 8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 20)) (co _)) (co _)) (O.pow_mem mk 10)))

noncomputable def c4W0d : Term55 := (.add (.mul (.mul (.mul (.mul (.neg (.lit 6)) (.atom 3)) (.atom 7)) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.mul (.mul (.mul (.mul (.lit 6) (.atom 4)) (.atom 7)) (.pow (.atom 2) 2)) (.pow (.atom 0) 8)))
theorem m4W0d {O : ValuationSubring K} (co : ConstantsIn O) (mk : k h ∈ O) :
    read55 h r c4W0d ∈ O := by
  exact (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 6)) (co _)) (co _)) (O.pow_mem (co _) 2)) (O.pow_mem mk 10)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 6) (co _)) (co _)) (O.pow_mem (co _) 2)) (O.pow_mem mk 8)))

noncomputable def c5W0d : Term55 := (.mul (.neg (.lit 24)) (.pow (.atom 0) 12))
theorem m5W0d {O : ValuationSubring K} (co : ConstantsIn O) (mk : k h ∈ O) :
    read55 h r c5W0d ∈ O := by
  exact (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 24)) (O.pow_mem mk 12))

noncomputable def c6W0d : Term55 := (.add (.add (.mul (.mul (.lit 24) (.pow (.atom 2) 2)) (.pow (.atom 0) 8)) (.mul (.mul (.mul (.lit 4) (.atom 2)) (.atom 3)) (.pow (.atom 0) 12))) (.mul (.mul (.mul (.lit 28) (.atom 2)) (.atom 4)) (.pow (.atom 0) 10)))
theorem m6W0d {O : ValuationSubring K} (co : ConstantsIn O) (mk : k h ∈ O) :
    read55 h r c6W0d ∈ O := by
  exact (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 24) (O.pow_mem (co _) 2)) (O.pow_mem mk 8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 4) (co _)) (co _)) (O.pow_mem mk 12))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 28) (co _)) (co _)) (O.pow_mem mk 10)))

noncomputable def c7W0d : Term55 := (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.neg (.lit 16)) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)) (.mul (.mul (.lit 48) (.pow (.atom 2) 4)) (.pow (.atom 0) 4))) (.mul (.mul (.mul (.neg (.lit 40)) (.atom 4)) (.pow (.atom 2) 3)) (.pow (.atom 0) 6))) (.mul (.mul (.mul (.neg (.lit 8)) (.pow (.atom 2) 2)) (.pow (.atom 0) 8)) (.pow (.atom 4) 2))) (.mul (.mul (.mul (.lit 16) (.atom 6)) (.pow (.atom 2) 2)) (.pow (.atom 0) 10))) (.mul (.mul (.mul (.lit 80) (.atom 3)) (.pow (.atom 2) 3)) (.pow (.atom 0) 8))) (.mul (.mul (.mul (.mul (.neg (.lit 8)) (.atom 2)) (.atom 3)) (.atom 8)) (.pow (.atom 0) 10))) (.mul (.mul (.mul (.mul (.neg (.lit 8)) (.atom 3)) (.atom 4)) (.pow (.atom 2) 2)) (.pow (.atom 0) 10)))
theorem m7W0d {O : ValuationSubring K} (co : ConstantsIn O) (mk : k h ∈ O) :
    read55 h r c7W0d ∈ O := by
  exact (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 16)) (O.pow_mem (co _) 2)) (O.pow_mem mk 10)) (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 48) (O.pow_mem (co _) 4)) (O.pow_mem mk 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 40)) (co _)) (O.pow_mem (co _) 3)) (O.pow_mem mk 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 8)) (O.pow_mem (co _) 2)) (O.pow_mem mk 8)) (O.pow_mem (co _) 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 16) (co _)) (O.pow_mem (co _) 2)) (O.pow_mem mk 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 80) (co _)) (O.pow_mem (co _) 3)) (O.pow_mem mk 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 8)) (co _)) (co _)) (co _)) (O.pow_mem mk 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 8)) (co _)) (co _)) (O.pow_mem (co _) 2)) (O.pow_mem mk 10)))

noncomputable def c8W0d : Term55 := (.add (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.pow (.atom 0) 8)) (.mul (.mul (.mul (.neg (.lit 8)) (.atom 2)) (.atom 4)) (.pow (.atom 0) 10)))
theorem m8W0d {O : ValuationSubring K} (co : ConstantsIn O) (mk : k h ∈ O) :
    read55 h r c8W0d ∈ O := by
  exact (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 16) (O.pow_mem (co _) 2)) (O.pow_mem mk 8)) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 8)) (co _)) (co _)) (O.pow_mem mk 10)))

noncomputable def c9W0d : Term55 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.lit 16) (.pow (.atom 2) 6)) (.mul (.mul (.neg (.lit 16)) (.pow (.atom 2) 4)) (.pow (.atom 0) 6))) (.mul (.mul (.mul (.neg (.lit 32)) (.atom 4)) (.pow (.atom 2) 5)) (.pow (.atom 0) 2))) (.mul (.mul (.mul (.neg (.lit 4)) (.atom 3)) (.pow (.atom 2) 3)) (.pow (.atom 0) 10))) (.mul (.mul (.mul (.neg (.lit 2)) (.atom 5)) (.pow (.atom 2) 3)) (.pow (.atom 0) 8))) (.mul (.mul (.mul (.lit 12) (.atom 6)) (.pow (.atom 2) 4)) (.pow (.atom 0) 6))) (.mul (.mul (.mul (.lit 14) (.atom 4)) (.pow (.atom 2) 3)) (.pow (.atom 0) 8))) (.mul (.mul (.mul (.lit 16) (.pow (.atom 2) 4)) (.pow (.atom 3) 2)) (.pow (.atom 0) 8))) (.mul (.mul (.mul (.lit 16) (.pow (.atom 2) 4)) (.pow (.atom 0) 4)) (.pow (.atom 4) 2))) (.mul (.mul (.mul (.lit 44) (.atom 3)) (.pow (.atom 2) 5)) (.pow (.atom 0) 4))) (.mul (.mul (.mul (.atom 4) (.pow (.atom 2) 3)) (.pow (.atom 3) 2)) (.pow (.atom 0) 10))) (.mul (.mul (.mul (.mul (.neg (.lit 43)) (.atom 3)) (.atom 4)) (.pow (.atom 2) 4)) (.pow (.atom 0) 6))) (.mul (.mul (.mul (.mul (.neg (.lit 8)) (.atom 4)) (.atom 6)) (.pow (.atom 2) 3)) (.pow (.atom 0) 8))) (.mul (.mul (.mul (.mul (.neg (.lit 6)) (.atom 3)) (.atom 8)) (.pow (.atom 2) 3)) (.pow (.atom 0) 6))) (.mul (.mul (.mul (.mul (.neg (.lit 4)) (.atom 8)) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.pow (.atom 0) 10))) (.mul (.mul (.mul (.mul (.lit 2) (.atom 3)) (.atom 6)) (.pow (.atom 2) 3)) (.pow (.atom 0) 10))) (.mul (.mul (.mul (.mul (.lit 2) (.atom 3)) (.pow (.atom 2) 3)) (.pow (.atom 0) 8)) (.pow (.atom 4) 2))) (.mul (.mul (.mul (.mul (.mul (.lit 4) (.atom 3)) (.atom 4)) (.atom 8)) (.pow (.atom 2) 2)) (.pow (.atom 0) 8)))
theorem m9W0d {O : ValuationSubring K} (co : ConstantsIn O) (mk : k h ∈ O) :
    read55 h r c9W0d ∈ O := by
  exact (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 16) (O.pow_mem (co _) 6)) (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 16)) (O.pow_mem (co _) 4)) (O.pow_mem mk 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 32)) (co _)) (O.pow_mem (co _) 5)) (O.pow_mem mk 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 4)) (co _)) (O.pow_mem (co _) 3)) (O.pow_mem mk 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 2)) (co _)) (O.pow_mem (co _) 3)) (O.pow_mem mk 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 12) (co _)) (O.pow_mem (co _) 4)) (O.pow_mem mk 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 14) (co _)) (O.pow_mem (co _) 3)) (O.pow_mem mk 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 16) (O.pow_mem (co _) 4)) (O.pow_mem (co _) 2)) (O.pow_mem mk 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 16) (O.pow_mem (co _) 4)) (O.pow_mem mk 4)) (O.pow_mem (co _) 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 44) (co _)) (O.pow_mem (co _) 5)) (O.pow_mem mk 4))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (co _) (O.pow_mem (co _) 3)) (O.pow_mem (co _) 2)) (O.pow_mem mk 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 43)) (co _)) (co _)) (O.pow_mem (co _) 4)) (O.pow_mem mk 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 8)) (co _)) (co _)) (O.pow_mem (co _) 3)) (O.pow_mem mk 8))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 6)) (co _)) (co _)) (O.pow_mem (co _) 3)) (O.pow_mem mk 6))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (neg_mem (natCast_mem O.toSubring 4)) (co _)) (O.pow_mem (co _) 2)) (O.pow_mem (co _) 2)) (O.pow_mem mk 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 2) (co _)) (co _)) (O.pow_mem (co _) 3)) (O.pow_mem mk 10))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 2) (co _)) (O.pow_mem (co _) 3)) (O.pow_mem mk 8)) (O.pow_mem (co _) 2))) (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 4) (co _)) (co _)) (co _)) (O.pow_mem (co _) 2)) (O.pow_mem mk 8)))

noncomputable def tail0d : Term55 :=
  (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul c0W0d (.pow w0d 2)) u0d)
  (.mul c1W0d (.pow w0d 2)))
  (.mul (.mul c2W0d w0d) u0d))
  (.mul (.mul c3W0d w0d) (.der u0d)))
  (.mul c4W0d w0d))
  (.mul c5W0d (.pow u0d 3)))
  (.mul c6W0d (.pow u0d 2)))
  (.mul c7W0d u0d))
  (.mul c8W0d (.der (.der u0d))))
  c9W0d)

noncomputable def top0d : Term55 :=
  .mul (.mul (.lit 8) (.pow (.atom 0) 12))
    (.add (.add (.add (.neg (.mul (.pow w0d 2) (.pow u0d 2)))
      (.mul (.mul (.mul (.lit 5) w0d) u0d) (.der u0d)))
      (.mul (.mul (.lit 2) u0d) (.der (.der u0d))))
      (.mul (.lit 2) (.pow (.der u0d) 2)))

noncomputable def checkTerm0d : Term55 :=
  .sub (.mul (.mul (.mul (.lit 2) (.pow (.atom 2) 3)) (.pow (.atom 0) 8)) originalP59)
    (.add top0d tail0d)

set_option maxHeartbeats 500000000 in
theorem certificate0d : zeroCheck (codeW0d checkTerm0d) = true := by decide +kernel

end QSR.Integration.Ord.AxisField.Lower
