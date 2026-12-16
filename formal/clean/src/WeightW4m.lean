import LowW4m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4m
open Drift4d Spectrum4j
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 lowQ lowJ chartE)

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {R : Subring K}
variable {σ τ : ℕ → K} {r s A d E x y z : K} {i j k l : ℕ}

noncomputable def Fil (R : Subring K) (A d : K) (i j : ℕ) (x : K) : Prop :=
  ∃ u ∈ R, x=A^i*d^j*u

theorem plain (h : x ∈ R) : Fil R A d 0 0 x :=
  ⟨x,h,by simp⟩

theorem Fil.zero (R : Subring K) (A d : K) (i j : ℕ) : Fil R A d i j 0 :=
  ⟨0,R.zero_mem,by simp⟩

theorem Fil.add (h : Fil R A d i j x) (g : Fil R A d i j y) : Fil R A d i j (x+y) := by
  obtain ⟨u,a,rfl⟩ := h
  obtain ⟨v,b₀,rfl⟩ := g
  exact ⟨_,R.add_mem a b₀,by rw [mul_add]⟩

theorem Fil.sub (h : Fil R A d i j x) (g : Fil R A d i j y) : Fil R A d i j (x-y) := by
  obtain ⟨u,a,rfl⟩ := h
  obtain ⟨v,b₀,rfl⟩ := g
  exact ⟨_,R.sub_mem a b₀,by rw [mul_sub]⟩

theorem Fil.mul (h : Fil R A d i j x) (g : y ∈ R) : Fil R A d i j (y*x) := by
  obtain ⟨u,a,rfl⟩ := h
  exact ⟨_,R.mul_mem g a,by ring⟩

theorem Fil.right (h : Fil R A d i j x) (g : y ∈ R) : Fil R A d i j (x*y) := by
  rw [mul_comm];exact h.mul g

theorem Fil.product (h : Fil R A d i j x) (g : Fil R A d k l y) :
    Fil R A d (i+k) (j+l) (x*y) := by
  obtain ⟨u,a,rfl⟩ := h
  obtain ⟨v,b₀,rfl⟩ := g
  exact ⟨_,R.mul_mem a b₀,by rw [pow_add,pow_add];ring⟩

theorem Fil.down (h : Fil R A d i j x) (ha : A∈R) (hd : d∈R) (p : k ≤ i) (q : l ≤ j) :
    Fil R A d k l x := by
  obtain ⟨u,a,rfl⟩ := h
  obtain ⟨i',rfl⟩ := Nat.exists_eq_add_of_le p
  obtain ⟨j',rfl⟩ := Nat.exists_eq_add_of_le q
  exact ⟨_,R.mul_mem (R.mul_mem (R.pow_mem ha i') (R.pow_mem hd j')) a,
    by rw [pow_add,pow_add];ring⟩

theorem Fil.chain (h : Fil R A d i j x) (e₀ : x-y=z) (a : Fil R A d i j z) :
    Fil R A d i j y := by
  rw [←e₀] at a
  simpa only [sub_sub_cancel] using h.sub a

abbrev Tag := ℕ × ℕ × Bool
noncomputable def mark (f : ℕ → Tag) : Form65 → Tag :=
  @Form65.rec (fun _ => Tag) (fun z => if z=0 then (3,2,true) else (0,0,true)) f
    (fun _ _ a c => (min a.1 c.1,min a.2.1 c.2.1,a.2.2 && c.2.2))
    (fun _ _ a c => (a.1+c.1,a.2.1+c.2.1,a.2.2 && c.2.2))

noncomputable def enough (f : ℕ → Tag) (i j : ℕ) (q : Form65) : Bool :=
  let t := mark f q
  t.2.2 && (decide (i≤t.1) && decide (j≤t.2.1))

structure Marks (R : Subring K) (A d : K) (τ : ℕ → K) (f : ℕ → Tag) : Prop where
  ma : A∈R
  dd : d∈R
  atom : ∀ j, (f j).2.2=true → Fil R A d (f j).1 (f j).2.1 (τ j)

variable {f : ℕ → Tag}

theorem Marks.weights (h : Marks R A d τ f) (q : Form65)
    (ok : (mark f q).2.2=true) :
    Fil R A d (mark f q).1 (mark f q).2.1 (q.eval τ) := by
  induction q with
  | lit n =>
    by_cases a : n=0
    · subst n
      change Fil _ _ _ _ _ ((0 : ℤ) : K)
      rw [Int.cast_zero];exact Fil.zero _ _ _ _ _
    · simp only [mark,if_neg a]
      exact plain (intCast_mem R n)
  | atom j => exact h.atom j ok
  | add x y p q =>
    change ((mark f x).2.2 && (mark f y).2.2)=true at ok
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp ok
    exact ((p a).down h.ma h.dd (min_le_left _ (mark f y).1) (min_le_left _ (mark f y).2.1)).add
      ((q c).down h.ma h.dd (min_le_right _ _) (min_le_right _ _))
  | mul x y p q =>
    change ((mark f x).2.2 && (mark f y).2.2)=true at ok
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp ok
    exact (p a).product (q c)

theorem Marks.check (h : Marks R A d τ f) (q : Form65) (ok : enough f i j q=true) :
    Fil R A d i j (q.eval τ) := by
  obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp c
  exact (h.weights q a).down h.ma h.dd (of_decide_eq_true u) (of_decide_eq_true v)

noncomputable def outside (j : ℕ) : Tag :=
  if j=9 then (1,0,true) else if j=10 then (0,1,true)
  else if 34≤j ∧ j≤36 then (1,1,true) else (0,0,decide (usable j))
noncomputable def localTag (j : ℕ) : Tag :=
  if j=9 then (1,0,true) else if j=10 then (0,1,true)
  else if j=12 ∨ j=14 ∨ j=15 then (1,1,true) else (0,0,decide (j<16))

end Face4m
end QSR.Integration.Ord.AxisField.Lower
