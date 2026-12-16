import Obtain139
import Max139
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η ρ : K}
    {σ : ℕ → K} {aa y d : ResidueField O}

def Edges139 (O : ValuationSubring K) (σ : ℕ → K) : Prop :=
  ∃ s : K, s ≠ 0 ∧ Bound139 O σ s ∧
      (¬ Tiny134 O s (varX139.eval σ) ∨
       ¬ Tiny134 O s (varV139.eval σ) ∨
       ¬ Tiny134 O s (varB139.eval σ) ∨
       ¬ Tiny134 O s (varA139.eval σ)) ∧
      Tiny134 O s (varM139.eval σ) ∧ Tiny134 O s (varN139.eval σ) ∧
      Tiny134 O s (varX139.eval σ+varV139.eval σ) ∧
      Tiny134 O s (3*varX139.eval σ-2*varB139.eval σ-2*varR139.eval σ-varJ139.eval σ)

theorem finish139 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (mi : ∀ j, σ j ∈ intrinsic h) (c : Base139 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (drive131 i).eval σ)
    (zp : fullP133.eval σ = 0) (zh : fullH133.eval σ = 0) (zg : fullG133.eval σ = 0) :
    Edges139 O σ := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have obs := obtain139 h co tan nd scale mi c ra na law zp zh zg
  have nA : varA139.eval σ ≠ 0 := by
    change σ 13*(σ 9*((4:ℤ):K))≠0
    exact mul_ne_zero c.nz (mul_ne_zero c.ng ((coef136 co 4).nonzero (by norm_num)))
  have get := max139 (O:=O) (U:=varU139.eval σ) (F:=varF139.eval σ) (L:=varL139.eval σ) (M:=varM139.eval σ) (N:=varN139.eval σ) (X:=varX139.eval σ) (V:=varV139.eval σ) (B:=varB139.eval σ) (A:=varA139.eval σ) nA
  have ok : ∃ s : K, s≠0 ∧ Bound139 O σ s ∧ (¬ Tiny134 O s (varX139.eval σ) ∨
       ¬ Tiny134 O s (varV139.eval σ) ∨
       ¬ Tiny134 O s (varB139.eval σ) ∨
       ¬ Tiny134 O s (varA139.eval σ)) := by
    suffices kill : ∀ s : K, varU139.eval σ/s ∈ O →
        varF139.eval σ/s ∈ O →
        varL139.eval σ/s ∈ O →
        varM139.eval σ/s ∈ O →
        varN139.eval σ/s ∈ O →
        varX139.eval σ/s ∈ O →
        varV139.eval σ/s ∈ O →
        varB139.eval σ/s ∈ O →
        varA139.eval σ/s ∈ O →
        Tiny134 O s (varX139.eval σ) →
        Tiny134 O s (varV139.eval σ) →
        Tiny134 O s (varB139.eval σ) →
        Tiny134 O s (varA139.eval σ) →
        Tiny134 O s (varU139.eval σ) ∧
        Tiny134 O s (varF139.eval σ) ∧
        Tiny134 O s (varL139.eval σ) ∧
        Tiny134 O s (varM139.eval σ) ∧
        Tiny134 O s (varN139.eval σ) by
      obtain ⟨s,ns,u,f,l,m,n,x,v,b,a,hx⟩ := get kill
      exact ⟨s,ns,⟨u,f,l,m,n,x,v,b,a⟩,hx⟩
    intro s u f l m n x v b a _ _ hb ha
    obtain ⟨hm,hn,_,_,last⟩ := obs s ⟨u,f,l,m,n,x,v,b,a⟩
    have pair : Tiny134 O s (varR139.eval σ) ∧ Tiny134 O s (varJ139.eval σ) := by
      constructor
      · convert ha.mul (O.mul_mem _ _ (O.mul_mem _ _ (c.mem 10) (c.mem 11)) (c.mem 2)) using 1
        simp only [varR139,varA139,Form65.eval]
        ring
      · have aux : (σ 0*σ 2*σ 10*(((6:ℤ):K)*σ 4+((-2:ℤ):K)*σ 5)) ∈ O :=
          O.mul_mem _ _ (O.mul_mem _ _ (O.mul_mem _ _ (c.mem 0) (c.mem 2)) (c.mem 10))
            (O.add_mem _ _ (O.mul_mem _ _ (intCast_mem O.toSubring _) (c.mem 4))
              (O.mul_mem _ _ (intCast_mem O.toSubring _) (c.mem 5)))
        convert ha.mul aux using 1
        simp only [varJ139,varA139,Form65.eval]
        push_cast
        ring
    obtain ⟨hu,hf,hl⟩ := last hb pair.1 pair.2
    exact ⟨hu,hf,hl,hm,hn⟩
  obtain ⟨s,ns,b,hs⟩ := ok
  obtain ⟨m,n,x,l,_⟩ := obs s b
  exact ⟨s,ns,b,hs,m,n,x,l⟩

end QSR.Integration.Ord.AxisField.Lower
