import Assembly110
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 29000000
set_option maxRecDepth 16000


def Cone112 (O : ValuationSubring K) (E T G : K) : Prop :=
  ∃ (σ : K) (t g : ResidueField O),
    (σ=T ∨ σ=G) ∧ σ ≠ 0 ∧ Reduces O σ 0 ∧ Reduces O (T/σ) t ∧ Reduces O (G/σ) g ∧
    (t=1 ∨ g=1) ∧ Reduces O (E/σ) 0 ∧
    Reduces O ((G*T*(G+2*T)/E)/σ) (-11*g-32*t) ∧
    ((∃ l, Reduces O (E/σ^2) l ∧ g*t*(g+2*t)+l*(11*g+32*t)=0 ∧
      (l=0 → g=0 ∨ t=0 ∨ g+2*t=0)) ∨ (Reduces O (σ^2/E) 0 ∧ 11*g+32*t=0))

variable {O : ValuationSubring K} {E T G σ : K} {t g : ResidueField O}

theorem weight112 (co : ConstantsIn O) (ne : E ≠ 0)
    (choice : σ=T ∨ σ=G) (ns : σ ≠ 0) (ts : Reduces O σ 0)
    (st : Reduces O (T/σ) t) (sg : Reduces O (G/σ) g) (unit : t=1 ∨ g=1)
    (se : Reduces O (E/σ) 0)
    (sq : Reduces O ((G*T*(G+2*T)/E)/σ) (-11*g-32*t)) : Cone112 O E T G := by
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have q := (sg.mul st).mul (sg.add (two.mul st))
  refine ⟨σ,t,g,choice,ns,ts,st,sg,unit,se,sq,?_⟩
  by_cases h : E/σ^2 ∈ O
  · left
    obtain ⟨l,rl⟩ : ∃ l, Reduces O (E/σ^2) l := ⟨_, Reduces.self (⟨_,h⟩:O)⟩
    have eq : g*t*(g+2*t)=(-11*g-32*t)*l := by
      apply q.unique
      convert sq.mul rl using 1
      field_simp [ne,ns]
      <;> ring
    refine ⟨l,rl,by linear_combination eq,?_⟩
    intro l0
    rw [l0,mul_zero,mul_eq_zero,mul_eq_zero] at eq
    exact or_assoc.mp eq
  · right
    have v := (O.mem_or_inv_mem _).resolve_left h
    obtain ⟨l,rl⟩ : ∃ l, Reduces O ((E/σ^2)⁻¹) l := ⟨_, Reduces.self (⟨_,v⟩:O)⟩
    have z : l=0 := by
      by_contra nz
      have mem := as_member (rl.inv nz)
      rw [inv_inv] at mem
      exact h mem
    rw [z,inv_div] at rl
    have eq : -11*g-32*t=g*t*(g+2*t)*0 := by
      apply sq.unique
      convert q.mul rl using 1
      field_simp [ne,ns]
      <;> ring
    exact ⟨rl,by linear_combination -eq⟩

def Test112 (O : ValuationSubring K) (E T G : K) : Prop :=
  ∀ (σ : K) (t g e : ResidueField O), σ ≠ 0 → Reduces O σ 0 → Reduces O (T/σ) t →
    Reduces O (G/σ) g → Reduces O (E/σ) e →
    e=0 ∧ Reduces O ((G*T*(G+2*T)/E)/σ) (-11*g-32*t)

theorem cone112 (co : ConstantsIn O) (ne : E ≠ 0) (ng : G ≠ 0)
    (re : Reduces O E 0) (rt : Reduces O T 0) (rg : Reduces O G 0)
    (test : Test112 O E T G) : Cone112 O E T G := by
  obtain ⟨σ,t,g,choice,ns,ts,st,sg,unit⟩ :
      ∃ (σ : K) (t g : ResidueField O), (σ=T ∨ σ=G) ∧ σ ≠ 0 ∧ Reduces O σ 0 ∧
        Reduces O (T/σ) t ∧ Reduces O (G/σ) g ∧ (t=1 ∨ g=1) := by
    by_cases m : T/G ∈ O
    · exact ⟨G,_,1,.inr rfl,ng,rg,Reduces.self (⟨_,m⟩ : O),
        by rw [div_self ng]; exact Reduces.one O,.inr rfl⟩
    have n : T ≠ 0 := by
      intro hx
      apply m
      rw [hx,zero_div]
      exact O.zero_mem
    have mg := (O.mem_or_inv_mem _).resolve_left m
    rw [inv_div] at mg
    exact ⟨T,1,_,.inl rfl,n,rt,by rw [div_self n]; exact Reduces.one O,
      Reduces.self (⟨_,mg⟩:O),.inl rfl⟩
  by_cases m : E/σ ∈ O
  · obtain ⟨l,sl⟩ : ∃ l, Reduces O (E/σ) l := ⟨_,Reduces.self (⟨_,m⟩:O)⟩
    obtain ⟨rfl,rs⟩ := test σ t g l ns ts st sg sl
    exact weight112 co ne choice ns ts st sg unit sl rs
  have v := (O.mem_or_inv_mem _).resolve_left m
  rw [inv_div] at v
  obtain ⟨l,rl⟩ : ∃ l, Reduces O (σ/E) l := ⟨_, Reduces.self (⟨_,v⟩:O)⟩
  have a := st.mul rl
  have b := sg.mul rl
  rw [div_mul_div_cancel₀ ns] at a b
  have h := (test E _ _ 1 ne re a b (by rw [div_self ne]; exact Reduces.one O)).1
  exact (one_ne_zero h).elim

end QSR.Integration.Ord.AxisField.Lower

