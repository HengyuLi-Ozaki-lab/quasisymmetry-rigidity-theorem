import JetBJ
import CoeffsBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB

variable {F : Type} [_root_.Field F]
private theorem imagValueBJ {σ : ℕ → F} (sq : σ 0 ^ 2 = -1) (m : ℕ) :
    (-1:F)^(m % 65536 / 2) * Pack.value σ (squareIndex65 m) = Pack.value σ m := by
  have hz : 0 ∈ Finset.range 36 := by decide
  have hm : digit m 0 = 2 * (m % 65536 / 2) + digit (squareIndex65 m) 0 := by
    simp only [digit, pow_zero, Nat.div_one, squareIndex65]
    omega
  have hp : ∏ i ∈ (Finset.range 36).erase 0, σ i ^ digit (squareIndex65 m) i =
      ∏ i ∈ (Finset.range 36).erase 0, σ i ^ digit m i := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [squareDigit65 m i (Finset.mem_erase.mp hi).1]
  unfold Pack.value
  rw [← Finset.mul_prod_erase _ (fun i => σ i ^ digit (squareIndex65 m) i) hz,
    ← Finset.mul_prod_erase _ (fun i => σ i ^ digit m i) hz, hp, hm, pow_add, pow_mul, sq, mul_assoc]

theorem imagSpecBJ {σ : ℕ → F} (sq : σ 0 ^ 2 = -1) (p : Raw) :
    (imag131 p).meaning σ = p.meaning σ := by
  induction p with
  | nil => rfl
  | node i u p ih =>
    change ((Raw.cons (squareIndex65 i) (u * (-1:ℤ)^(i%65536/2)) .nil).plus
      (imag131 p)).meaning σ = _
    rw [Raw.plus_spec, Raw.cons_spec, ih, Raw.mn, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one, mul_assoc, imagValueBJ sq]
    change (u:F) * Pack.value σ i + 0 + _ = _
    rw [add_zero]

theorem evalZero {σ : ℕ → F} (sq : σ 0 ^ 2 = -1)
    {p : Form65} (test : exactBF p=true) : p.eval σ=0 := by
  obtain ⟨ok,empty⟩ := Bool.and_eq_true_iff.mp test
  have hp : imag131 p.code.p = .nil := by
    cases h : imag131 p.code.p with
    | nil => rfl
    | node => rw [h] at empty; exact False.elim (Bool.false_ne_true empty)
  have eq := imagSpecBJ sq p.code.p
  rw [hp,form_codeBB σ p ok] at eq
  exact eq.symm
theorem evalSubst (f : ℕ → Form65) (P : Form65) (σ : ℕ → F) :
    (mapForm f P).eval σ=P.eval (fun j => (f j).eval σ) := by
  induction P with
  | lit z => rfl
  | atom j => rfl
  | add a b ha hb =>
    change (mapForm f a).eval σ + (mapForm f b).eval σ = _
    rw [ha,hb];rfl
  | mul a b ha hb =>
    change (mapForm f a).eval σ * (mapForm f b).eval σ = _
    rw [ha,hb];rfl


theorem evalEq {σ : ℕ → F} (sq : σ 0 ^ 2 = -1)
    {p q : Form65} (test : exactBF (subHW1j p q)=true) : p.eval σ=q.eval σ := by
  have e := evalZero sq test
  rwa [subHW1j_evalBB,sub_eq_zero] at e

noncomputable def first (j : ℕ) : Form65 := if j=13 ∨ j=18 then .lit 0 else .atom j
noncomputable def midway (j : ℕ) : Form65 :=
  if j=10 then .mul (.lit 2) (.atom 12)
  else if j=11 then .mul (.lit (-8)) (.atom 12)
  else first j
noncomputable def center (j : ℕ) : Form65 :=
  if j=10 then .mul (.lit 4) (.mul (.atom 9) (.atom 14))
  else if j=11 then .mul (.lit (-16)) (.mul (.atom 9) (.atom 14))
  else if j=12 then .mul (.lit 2) (.mul (.atom 9) (.atom 14))
  else first j
noncomputable def dir (j : ℕ) : Form65 := if j=10 ∨ j=11 ∨ j=12 then .atom j else .lit 0
noncomputable def lin : Form65 → Form65 :=
  @Form65.rec (fun _ => Form65) (fun _ => .lit 0) dir
    (fun _ _ x y => .add x y)
    (fun p q x y => .add (.mul x (mapForm center q)) (.mul (mapForm center p) y))
noncomputable def row (p q : Form65) : Form65 := .add (lin p) (.mul (.atom 18) (mapForm center q))

variable {O : ValuationSubring K} {ω Ω : ℕ → K} {p : Form65} {ψ : K}
variable {ν : ℕ → ResidueField O}

theorem substitute (co : ConstantsIn O) (s : ∀ j, Reduces O (ω j) (ν j)) (p : Form65) :
    Reduces O (p.eval ω) (p.eval ν) := by
  induction p with
  | lit z =>
    simpa only [map_intCast,lit_evalBB] using co.specialize (z:ℂ)
  | atom j => exact s j
  | add a b ea eb => exact ea.add eb
  | mul a b ea eb => exact ea.mul eb

theorem linearize (co : ConstantsIn O)
    (input : ∀ j, Reduces O (ω j) ((center j).eval ν) ∧ Reduces O (Ω j) ((center j).eval ν) ∧
      Reduces O ((ω j-Ω j)/ψ) ((dir j).eval ν))
    (p : Form65) :
    Reduces O (p.eval ω) ((mapForm center p).eval ν) ∧
    Reduces O (p.eval Ω) ((mapForm center p).eval ν) ∧
    Reduces O ((p.eval ω-p.eval Ω)/ψ) ((lin p).eval ν) := by
  induction p with
  | lit z =>
    have r : Reduces O (z:K) (z:ResidueField O) := by simpa only [map_intCast] using co.specialize (z:ℂ)
    refine ⟨r,r,?_⟩
    change Reduces O (((z:K)-z)/ψ) ((0:ℤ):ResidueField O)
    rw [sub_self,zero_div,Int.cast_zero]
    exact Reduces.zero O
  | atom j => exact input j
  | add p q a b =>
    refine ⟨a.1.add b.1,a.2.1.add b.2.1,?_⟩
    rw [add_evalBB,add_evalBB,add_sub_add_comm,add_div]
    exact a.2.2.add b.2.2
  | mul p q a b =>
    refine ⟨a.1.mul b.1,a.2.1.mul b.2.1,?_⟩
    rw [mul_evalBB,mul_evalBB,
        show p.eval ω*q.eval ω-p.eval Ω*q.eval Ω=(p.eval ω-p.eval Ω)*q.eval ω+
          p.eval Ω*(q.eval ω-q.eval Ω) by ring,add_div,←div_mul_eq_mul_div,mul_div_assoc]
    exact (a.2.2.mul b.1).add (a.2.1.mul b.2.2)

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
