import RawT1

/-! Binary accumulation for sparse products. An occupied slot stores a sum of
power-of-two-many rows even if the row entries cancel. This lets the position
of a carry be determined without inspecting a partially evaluated row. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.Raw
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
variable {F : Type} [Field F] {p q : Raw} {b d : ℕ}

private noncomputable def carry : List (Option Raw) → Raw → List (Option Raw) :=
  @List.rec (Option Raw) (fun _ => Raw → List (Option Raw))
    (fun x => [some x])
    (fun a t f x => @Option.rec Raw (fun _ => List (Option Raw))
      (some x :: t) (fun z => none :: f (x.plus z)) a)

private noncomputable def pile (p q : Raw) : List (Option Raw) :=
  @Raw.rec (fun _ => List (Option Raw)) []
    (fun i u _ z => carry z (times i u q)) p

private noncomputable def merge : List (Option Raw) → Raw :=
  @List.rec (Option Raw) (fun _ => Raw) .nil
    (fun a _ r => @Option.rec Raw (fun _ => Raw) r (fun z => z.plus r) a)

private noncomputable def bounded (b : ℕ) : List (Option Raw) → Prop :=
  @List.rec (Option Raw) (fun _ => Prop) True
    (fun a _ r => @Option.rec Raw (fun _ => Prop) r (fun z => z.cap b ∧ r) a)

private theorem merge_cap {s : List (Option Raw)} (h : bounded b s) : (merge s).cap b := by
  induction s with
  | nil => trivial
  | cons a s ih =>
    cases a with
    | none => exact ih h
    | some x => exact plus_cap h.1 (ih h.2)

private theorem carry_spec (σ : ℕ → F) {s : List (Option Raw)} (hs : bounded b s)
    (hp : p.cap b) :
    meaning σ (merge (carry s p)) = meaning σ p + meaning σ (merge s) ∧
      bounded b (carry s p) := by
  induction s generalizing p with
  | nil => exact ⟨plus_spec σ p .nil,hp,trivial⟩
  | cons a s ih =>
    cases a with
    | none => exact ⟨plus_spec σ p (merge s),hp,hs⟩
    | some z =>
      obtain ⟨e,c⟩ := ih hs.2 (plus_cap hp hs.1)
      refine ⟨?_,c⟩
      change meaning σ (merge (carry s (p.plus z))) =
        meaning σ p + meaning σ (z.plus (merge s))
      rw [e,plus_spec,plus_spec,add_assoc]

private theorem pile_spec (σ : ℕ → F) (hp : p.cap d) (hq : q.cap b)
    (le : d+b < 65536) :
    meaning σ (merge (pile p q)) = meaning σ p * meaning σ q ∧
      bounded (d+b) (pile p q) := by
  induction p with
  | nil => exact ⟨(zero_mul _).symm,trivial⟩
  | node i u p ih =>
    obtain ⟨e,c⟩ := ih hp.2
    obtain ⟨f,a⟩ := times_spec σ hp.1 u hq le
    obtain ⟨g,z⟩ := carry_spec σ c a
    refine ⟨g.trans ?_,z⟩
    rw [e,f,mn,add_mul]

noncomputable def fast (p q : Raw) : Raw :=
  @Raw.rec (fun _ => Raw) .nil
    (fun i u r _ => @Raw.rec (fun _ => Raw) (times i u q)
      (fun _ _ _ _ => @Raw.rec (fun _ => Raw) .nil
        (fun j v s _ => @Raw.rec (fun _ => Raw) (times j v p)
          (fun _ _ _ _ => merge (pile p q)) s) q) r) p

theorem fast_spec (σ : ℕ → F) (hp : p.cap d) (hq : q.cap b) (le : d+b < 65536) :
    meaning σ (p.fast q) = meaning σ p * meaning σ q ∧ (p.fast q).cap (d+b) := by
  cases p with
  | nil => exact ⟨(zero_mul _).symm,trivial⟩
  | node i u p =>
    cases p with
    | nil =>
      obtain ⟨e,c⟩ := times_spec σ hp.1 u hq le
      refine ⟨e.trans ?_,c⟩
      rw [mn,show meaning σ .nil = 0 from rfl,add_zero]
    | node i' u' p =>
      cases q with
      | nil => exact ⟨(mul_zero _).symm,trivial⟩
      | node j v q =>
        cases q with
        | nil =>
          have le' : b+d < 65536 := by rwa [Nat.add_comm]
          obtain ⟨e,c⟩ := times_spec σ hq.1 v hp le'
          rw [Nat.add_comm d b]
          refine ⟨e.trans ?_,c⟩
          rw [mul_comm, mn σ j v,show meaning σ .nil = 0 from rfl,add_zero]
        | node j' v' q =>
          obtain ⟨e,c⟩ := pile_spec σ hp hq le
          exact ⟨e,merge_cap c⟩

end QSR.Integration.Ord.AxisField.Lower.PackT.Raw
