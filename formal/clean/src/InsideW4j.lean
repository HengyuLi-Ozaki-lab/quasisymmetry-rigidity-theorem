import RootW4j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 160000000
set_option maxRecDepth 74000
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}

open Drift4d
variable {σ : ℕ → K} {R : Subring K}

def roots (σ : ℕ → K) : Fin 9 → K :=
  ![σ 9, base σ, σ 10, σ 11, σ 1,(σ 1)⁻¹, xi.eval σ/σ 9,zc.eval σ/σ 9,pc.eval σ/σ 9]

def chartRing (σ : ℕ → K) : Subring K :=
  Subring.closure (Set.range (roots σ) ∪ Set.range (algebraMap ℂ K))

theorem root (σ : ℕ → K) (j : Fin 9) : roots σ j ∈ chartRing σ :=
  Subring.subset_closure (.inl ⟨j,rfl⟩)

theorem fixed (σ : ℕ → K) (v : ℂ) : algebraMap ℂ K v ∈ chartRing σ :=
  Subring.subset_closure (.inr ⟨v,rfl⟩)

def usable (j : ℕ) : Prop := j<15 ∨ (26≤j ∧ j≤33)
noncomputable instance instUsable (j : ℕ) : Decidable (usable j) := by unfold usable;infer_instance

def usableForm : Form65 → Bool :=
  @Form65.rec (fun _ => Bool) (fun _ => true) (fun i => decide (usable i))
    (fun _ _ x y => x && y) (fun _ _ x y => x && y)

theorem readForm (slots : ∀ j, usable j → σ j∈R)
    (p : Form65) (ok : usableForm p=true) : p.eval σ∈R := by
  induction p with
  | lit n => exact intCast_mem R n
  | atom j => exact slots j (of_decide_eq_true ok)
  | add x y a b =>
    change (usableForm x && usableForm y)=true at ok
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    exact R.add_mem (a u) (b v)
  | mul x y a b =>
    change (usableForm x && usableForm y)=true at ok
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp ok
    exact R.mul_mem (a u) (b v)

def FixedSlots (σ : ℕ → K) :=
  ∀ j : ℕ, (j<9 ∧ j≠1 ∨ 26≤j ∧ j≤33) → ∃ v : ℂ, σ j=algebraMap ℂ K v

structure Inside (σ : ℕ → K) (R : Subring K) : Prop where
  slots : ∀ j, usable j → σ j∈R
  x : coreX140.eval σ/σ 9∈R
  v : coreV140.eval σ/σ 9∈R
  b : coreB140.eval σ/σ 9∈R

theorem inside (fr : FixedSlots σ) (na : σ 9 ≠ 0) (ng : σ 1 ≠ 0) :
    Inside σ (chartRing σ) := by
  let R := chartRing σ
  have mA : σ 9∈R := root σ 0
  have mg : σ 1∈R := root σ 4
  have ig : (σ 1)⁻¹∈R := root σ 5
  have mx : xi.eval σ/σ 9∈R := root σ 6
  have mz : zc.eval σ/σ 9∈R := root σ 7
  have mp : pc.eval σ/σ 9∈R := root σ 8
  have x : coreX140.eval σ/σ 9∈R := by
    convert R.mul_mem ig mz using 1
    change _ = _ * (σ 1 * coreX140.eval σ/σ 9)
    field_simp
  have v : coreV140.eval σ/σ 9∈R := by
    convert R.sub_mem (R.mul_mem ig mx) x using 1
    change _ = _ * (σ 1 * (coreX140.eval σ+coreV140.eval σ)/σ 9)-_
    field_simp
  have b : coreB140.eval σ/σ 9∈R := by
    convert R.sub_mem (R.sub_mem mx mz) mp using 1
    norm_num [xi,zc,pc,coreX140,coreV140,coreP140,coreB140,Form65.eval]
    ring
  have t : σ 13∈R := by
    have a : base σ∈R := root σ 1
    convert R.mul_mem a (R.pow_mem ig 2) using 1
    unfold base
    field_simp
  refine ⟨?_,x,v,b⟩
  intro j hj
  by_cases h0 : j<9 ∧ j≠1 ∨ 26≤j ∧ j≤33
  · obtain ⟨z,eq⟩ := fr j h0
    rw [eq];exact fixed σ z
  unfold usable at hj
  have cases : j=1 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact mg
  · exact mA
  · exact root σ 2
  · exact root σ 3
  · convert R.add_mem (R.mul_mem mA x) (R.mul_mem mg t) using 1
    rw [mul_div_cancel₀ _ na]
    norm_num [coreX140,Form65.eval]
  · exact t
  · convert R.sub_mem (R.sub_mem (R.mul_mem mA v)
      (R.mul_mem mg (R.mul_mem (by exact_mod_cast natCast_mem R 2 : (2:K)∈R) t))) R.one_mem using 1
    rw [mul_div_cancel₀ _ na]
    norm_num [coreV140,Form65.eval]
    ring

theorem Inside.piece (h : Inside σ R) (sq : σ 0^2 = -1) (na : σ 9 ≠ 0)
    {f a b v e : Form65} (ok : exact133 (sub f (parts a b v e)) = true)
    (ma : usableForm a=true) (mb : usableForm b=true)
    (mv : usableForm v=true) (me : usableForm e=true) :
    f.eval σ/σ 9 ∈ R := by
  have eq := exact_spec133 sq _ ok
  rw [read_sub] at eq
  rw [sub_eq_zero.mp eq]
  change (σ 9*a.eval σ+(coreX140.eval σ*b.eval σ+
    (coreV140.eval σ*v.eval σ+coreB140.eval σ*e.eval σ)))/σ 9 ∈ R
  rw [add_div,add_div,add_div,mul_div_cancel_left₀ _ na,
    mul_div_right_comm,mul_div_right_comm (coreV140.eval σ),mul_div_right_comm (coreB140.eval σ)]
  exact R.add_mem (readForm h.slots _ ma) (R.add_mem (R.mul_mem h.x (readForm h.slots _ mb))
    (R.add_mem (R.mul_mem h.v (readForm h.slots _ mv)) (R.mul_mem h.b (readForm h.slots _ me))))

theorem Inside.speeds (h : Inside σ R) (sq : σ 0^2 = -1) (na : σ 9 ≠ 0) :
    corrX.eval σ/σ 9∈R ∧ corrZ.eval σ/σ 9∈R ∧ corrP.eval σ/σ 9∈R := by
  refine ⟨h.piece sq na matchX ?_ ?_ ?_ ?_,h.piece sq na matchZ ?_ ?_ ?_ ?_,
    h.piece sq na matchP ?_ ?_ ?_ ?_⟩ <;> decide +kernel

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

