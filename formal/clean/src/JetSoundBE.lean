import JetBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE

open CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R S T : K} {σ : ℕ → K}

variable {D x y x' y' : K} {τ : ℕ → K} {A B' : Jet}

noncomputable def Same (O : ValuationSubring K) (a b : K) :=
  ∃ c, Reduces O a c ∧ Reduces O b c

theorem Same.refl (v : x∈O) : Same O x x :=
  ⟨_,Reduces.self (⟨x,v⟩ : O),Reduces.self (⟨x,v⟩ : O)⟩

theorem Same.add (p : Same O x x') (q : Same O y y') : Same O (x+y) (x'+y') := by
  obtain ⟨_,i,j⟩ := p
  obtain ⟨_,u,v⟩ := q
  exact ⟨_,i.add u,j.add v⟩

theorem Same.mul (p : Same O x x') (q : Same O y y') : Same O (x*y) (x'*y') := by
  obtain ⟨_,i,j⟩ := p
  obtain ⟨_,u,v⟩ := q
  exact ⟨_,i.mul u,j.mul v⟩

theorem Same.shiftL (p : Same O x x') (q : Reduces O y 0) : Same O (x+y) x' := by
  obtain ⟨_,i,j⟩ := p
  exact ⟨_,by simpa only [add_zero] using i.add q,j⟩

theorem Same.memL (p : Same O x x') : x∈O := by
  obtain ⟨_,i,_⟩ := p
  exact as_member i

structure Scaled (O : ValuationSubring K) (σ τ : ℕ → K) (D : K) : Prop where
  nd : D≠0
  sd : Reduces O D 0
  st : Reduces O (σ 13) 0
  sx : Reduces O (σ 10) 0
  slots : ∀ j, j=9 ∨ j=11 ∨ j=12 → τ j=σ j/D
  time : τ 13=σ 13^2/D
  plain : ∀ j, ¬(j=9 ∨ j=11 ∨ j=12) → j≠13 → τ j=σ j
  mem : ∀ j, τ j∈O

structure Approx (O : ValuationSubring K) (σ τ : ℕ → K) (D x : K) (A : Jet) : Prop where
  first : Same O (A.base.eval σ) (A.const.eval τ)
  slope : Same O (A.slope.eval σ) (A.rate.eval τ)
  last : Same O ((x-A.base.eval σ-σ 13*A.slope.eval σ)/D) (A.last.eval τ)

theorem Approx.add (p : Approx O σ τ D x A) (q : Approx O σ τ D y B') :
    Approx O σ τ D (x+y) (A.add B') := by
  constructor <;> simp only [Jet.add,evalSumF]
  · exact p.first.add q.first
  · exact p.slope.add q.slope
  · convert p.last.add q.last using 1
    ring

theorem Approx.init (f : Scaled O σ τ D) (p : Approx O σ τ D x A) :
    Same O (A.base.eval σ+σ 13*A.slope.eval σ) (A.const.eval τ) :=
  p.first.shiftL (smulW1f f.st p.slope.memL)

theorem Approx.total (f : Scaled O σ τ D) (p : Approx O σ τ D x A) :
    Same O x (A.const.eval τ) := by
  have k := (p.init f).shiftL (smulW1f f.sd p.last.memL)
  rw [mul_div_cancel₀ _ f.nd] at k
  convert k using 1
  ring

theorem Approx.mul (f : Scaled O σ τ D) (p : Approx O σ τ D x A) (q : Approx O σ τ D y B') :
    Approx O σ τ D (x*y) (A.mul B') := by
  constructor <;> simp only [Jet.mul,evalMulF,evalSumF,atom_evalHW1j]
  · exact p.first.mul q.first
  · exact (p.slope.mul q.first).add (p.first.mul q.slope)
  · have u : Same O (σ 13^2/D) (τ 13) := by
      rw [←f.time]
      exact Same.refl (f.mem _)
    convert ((p.last.mul (q.total f)).add ((p.init f).mul q.last)).add
      (u.mul (p.slope.mul q.slope)) using 1
    ring

theorem approxFlat (p : Form65) (f : Same O (p.eval σ) (p.eval τ)) :
    Approx O σ τ D (p.eval σ) (flatJet p) := by
  constructor <;> simp only [flatJet,lit_evalHW1j,Int.cast_zero,mul_zero,sub_self,sub_zero,zero_div]
  · exact f
  all_goals exact Same.refl (zero_mem O)

theorem approxAtom (f : Scaled O σ τ D) (j : ℕ) :
    Approx O σ τ D (σ j) (slot j) := by
  unfold slot
  by_cases a : j=9 ∨ j=11 ∨ j=12
  · rw [if_pos a]
    constructor <;> simp only [lit_evalHW1j,atom_evalHW1j,Int.cast_zero,mul_zero,sub_zero]
    · exact Same.refl (zero_mem O)
    · exact Same.refl (zero_mem O)
    · rw [←f.slots _ a]
      exact Same.refl (f.mem _)
  rw [if_neg a]
  by_cases b : j=13
  · rw [if_pos b,b]
    constructor <;> simp only [lit_evalHW1j,Int.cast_zero,Int.cast_one,mul_one,sub_zero,sub_self,zero_div]
    · exact Same.refl (zero_mem O)
    · exact Same.refl (one_mem O)
    · exact Same.refl (zero_mem O)
  rw [if_neg b]
  by_cases c : j=10
  · rw [if_pos c,c]
    constructor <;> simp only [lit_evalHW1j,atom_evalHW1j,Int.cast_zero,mul_zero,sub_zero,sub_self,zero_div]
    · exact ⟨_,f.sx,Reduces.zero O⟩
    all_goals exact Same.refl (zero_mem O)
  rw [if_neg c]
  refine approxFlat (σ:=σ) (.atom j) ?_
  rw [atom_evalHW1j,atom_evalHW1j,←f.plain _ a b]
  exact Same.refl (f.mem _)

theorem approximation (f : Scaled O σ τ D) (p : Form65) :
    Approx O σ τ D (p.eval σ) (jet p) := by
  induction p with
  | lit i =>
    apply approxFlat
    rw [lit_evalHW1j,lit_evalHW1j]
    exact Same.refl (intCast_mem O.toSubring i)
  | atom j => exact approxAtom f j
  | add _ _ p q => exact p.add q
  | mul _ _ p q => exact p.mul f q

theorem jetSound {p r : Form65} (f : Scaled O σ τ D) (q : σ 0^2= -1)
    (e : Tiny134 O D (p.eval σ)) (v : proved p r=true) : Reduces O (r.eval τ) 0 := by
  obtain ⟨t,k⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp t
  have qt : τ 0^2= -1 := by rw [f.plain 0 (by decide) (by decide),q]
  have eq := identityTrue qt k
  rw [subHW1j_eval,sub_eq_zero] at eq
  obtain ⟨c,i,j⟩ := (approximation f p).last
  rw [identityTrue q a,identityTrue q b,mul_zero,sub_zero,sub_zero] at i
  rw [eq,i.unique e] at j
  exact j

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
