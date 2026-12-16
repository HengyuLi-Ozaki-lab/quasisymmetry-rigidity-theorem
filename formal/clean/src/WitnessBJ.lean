import PaceBM
import ExactBJ
import ChoiceBF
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
variable {O : ValuationSubring K} {ω : ℕ → K} {ψ : K} {ν μ : ℕ → ResidueField O}
variable {p q : Form65}

noncomputable def tag (v : ℕ → F) (x y z e : F) (j : ℕ) :=
  if j=10 then x else if j=11 then y else if j=12 then z else if j=18 then e else v j

theorem image0 (v : ℕ → F) (x y z e : F)
    (u : v 13=0) (h : v 18=0)
    (d₁ : v 10=4*(v 9*v 14)) (d₂ : v 11= -16*(v 9*v 14)) (d₃ : v 12=2*(v 9*v 14)) :
    ∀ j, v j=(center j).eval (tag v x y z e) ∧ (pace j).eval v=v j := by
  intro j
  have q : v j=(center j).eval (tag v x y z e) := by
    by_cases a : j=10
    · subst j;simpa [center,mul_evalBB,lit_evalBB,atom_evalBB,tag] using d₁
    by_cases b : j=11
    · subst j;simpa [center,mul_evalBB,lit_evalBB,atom_evalBB,tag] using d₂
    by_cases c : j=12
    · subst j;simpa [center,mul_evalBB,lit_evalBB,atom_evalBB,tag] using d₃
    by_cases d : j=13
    · subst j;simp [center,first,lit_evalBB,u]
    by_cases f : j=18
    · subst j;simp [center,first,lit_evalBB,h]
    simp [center,first,tag,atom_evalBB,a,b,c,d,f]
  refine ⟨q,?_⟩
  by_cases a : j=10
  · subst j
    simp [pace,paceX,mul_evalBB,lit_evalBB,atom_evalBB,add_evalBB,powHW1j_evalBB,u,h,d₁];ring
  by_cases b : j=11
  · subst j
    simp [pace,paceY,mul_evalBB,lit_evalBB,atom_evalBB,add_evalBB,powHW1j_evalBB,u,h,d₂];ring
  by_cases c : j=12
  · subst j
    simp [pace,paceZ,mul_evalBB,lit_evalBB,atom_evalBB,add_evalBB,powHW1j_evalBB,u,h,d₃];ring
  simp [pace,atom_evalBB,a,b,c]

noncomputable def nearAt (ω : ℕ → K) (j : ℕ) := (pace j).eval ω

structure Slopes (O : ValuationSubring K) (ω : ℕ → K) (ψ : K) (μ : ℕ → ResidueField O) : Prop where
  witness : μ 10=1 ∨ μ 11=1 ∨ μ 12=1 ∨ μ 18=1
  read : ∀ j, Reduces O (ω j) ((center j).eval μ) ∧
    Reduces O (nearAt ω j) ((center j).eval μ) ∧
    Reduces O ((ω j-nearAt ω j)/ψ) ((dir j).eval μ)
  rad : Reduces O (ω 13^2/ψ) (μ 18)

theorem choose (co : ConstantsIn O) (read : ∀ j, Reduces O (ω j) (ν j))
    (u : ν 13=0) (h : ν 18=0) (nr : ω 13≠0)
    (d₁ : ν 10=4*(ν 9*ν 14)) (d₂ : ν 11= -16*(ν 9*ν 14)) (d₃ : ν 12=2*(ν 9*ν 14)) :
    ∃ ψ x y z r, Slopes O ω ψ (tag ν x y z r) := by
  classical
  let d (j : ℕ) := ω j-nearAt ω j
  obtain ⟨ψ,ne,W,D,A⟩ := choice O (ω 13^2) (pow_ne_zero _ nr) {d 10,d 11,d 12}
  simp only [Finset.mem_insert,Finset.mem_singleton] at A
  let x : O := ⟨d 10/ψ,D _ (by simp)⟩
  let y : O := ⟨d 11/ψ,D _ (by simp)⟩
  let z : O := ⟨d 12/ψ,D _ (by simp)⟩
  let r : O := ⟨ω 13^2/ψ,W⟩
  let μ := tag ν (residue O x) (residue O y) (residue O z) (residue O r)
  have hx : Reduces O (d 10/ψ) (μ 10) := Reduces.self x
  have hy : Reduces O (d 11/ψ) (μ 11) := Reduces.self y
  have hz : Reduces O (d 12/ψ) (μ 12) := Reduces.self z
  have hr : Reduces O (ω 13^2/ψ) (μ 18) := Reduces.self r
  refine ⟨ψ,_,_,_,_,?_,?_,hr⟩
  · have w (j : K) {b : ResidueField O} (k : Reduces O (j/ψ) b) (e : ψ=j) : b=1 := by
      rw [←e,div_self ne] at k
      exact k.unique (Reduces.one O)
    rcases A with e|e|e|e
    · exact Or.inr (Or.inr (Or.inr (w _ hr e)))
    · exact Or.inl (w _ hx e)
    · exact Or.inr (Or.inl (w _ hy e))
    · exact Or.inr (Or.inr (Or.inl (w _ hz e)))
  intro j
  have base := image0 ν (residue O x) (residue O y) (residue O z) (residue O r) u h d₁ d₂ d₃ j
  refine ⟨by rw [←base.1];exact read j,?_,?_⟩
  · rw [←base.1,←base.2]
    exact substitute co read (pace j)
  by_cases a : j=10
  · subst j;exact hx
  by_cases b : j=11
  · subst j;exact hy
  by_cases c : j=12
  · subst j;exact hz
  simp only [nearAt,pace,dir,a,b,c,if_false,false_or,atom_evalBB,lit_evalBB,
    Int.cast_zero,sub_self,zero_div]
  exact Reduces.zero O

theorem weaken {s x : K} (v : Tiny134 O s x) (ns : s≠0) (h : s/ψ∈O) : Reduces O (x/ψ) 0 := by
  have u := smulW1f v h
  rwa [div_mul_div_cancel₀ ns] at u

theorem Slopes.row0 (s : Slopes O ω ψ μ) (co : ConstantsIn O) (nr : ω 13≠0)
    (a : Tiny134 O (ω 13^2) (p.eval ω))
    (b : Tiny134 O (ω 13^2) (p.eval (nearAt ω)-ω 13^2*q.eval ω)) :
    (row p q).eval μ=0 := by
  have z := weaken a (pow_ne_zero _ nr) (as_member s.rad)
  have y := weaken b (pow_ne_zero _ nr) (as_member s.rad)
  have u := (linearize co s.read p).2.2.add (s.rad.mul (linearize co s.read q).1)
  have v := z.sub y
  rw [sub_self] at v
  rw [div_mul_eq_mul_div,←add_div,show p.eval ω-p.eval (nearAt ω)+ω 13^2*q.eval ω=
    p.eval ω-(p.eval (nearAt ω)-ω 13^2*q.eval ω) by ring,sub_div] at u
  rw [row,add_evalBB,mul_evalBB,atom_evalBB]
  exact u.unique v

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
