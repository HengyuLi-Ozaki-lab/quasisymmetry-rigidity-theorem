import FrameBE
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

theorem choose2 (O : ValuationSubring K) (x y : K) (ny : y≠0) :
    ∃ p, p≠0 ∧ (p=x ∨ p=y) ∧ x/p∈O ∧ y/p∈O := by
  rcases O.mem_or_inv_mem (x/y) with q|q
  · exact ⟨y,ny,Or.inr rfl,q,by rw [div_self ny];exact one_mem O⟩
  · rw [inv_div] at q
    by_cases nx : x=0
    · exact ⟨y,ny,Or.inr rfl,by rw [nx,zero_div];exact zero_mem O,
        by rw [div_self ny];exact one_mem O⟩
    exact ⟨x,nx,Or.inl rfl,by rw [div_self nx];exact one_mem O,q⟩

theorem transDominates {x y z : K} (u : x/y∈O) (v : y/z∈O) (m : y≠0) : x/z∈O := by
  rw [←div_mul_div_cancel₀ m]
  exact O.toSubring.mul_mem u v

theorem reducesSelf {x : K} (u : x∈O) : ∃ y, Reduces O x y :=
  ⟨_,Reduces.self (⟨x,u⟩ : O)⟩

theorem nzPrincipal {x y : K} {a : ResidueField O} (e : x=y) (n : x≠0)
    (r : Reduces O (y/x) a) : a≠0 := by
  rw [←e,div_self n] at r
  rw [r.unique (Reduces.one O)]
  exact one_ne_zero

theorem pick2 {a b : K} (nb : b≠0) (ra : Reduces O a 0) (rb : Reduces O b 0) :
    ∃ R, R≠0 ∧ Reduces O R 0 ∧ ∃ A B,
      Reduces O (a/R) A ∧ Reduces O (b/R) B ∧ (A≠0 ∨ B≠0) := by
  obtain ⟨R,n,p,ha,hb⟩ := choose2 O a b nb
  obtain ⟨A,u⟩ := reducesSelf ha
  obtain ⟨B,v⟩ := reducesSelf hb
  exact ⟨R,n,by rcases p with rfl|rfl <;> assumption,A,B,u,v,
    p.imp (fun h => nzPrincipal h n u) (fun h => nzPrincipal h n v)⟩

theorem pick4 {a b c d : K} (nd : d≠0) (ra : Reduces O a 0) (rb : Reduces O b 0)
    (rc : Reduces O c 0) (rd : Reduces O d 0) :
    ∃ R, R≠0 ∧ Reduces O R 0 ∧ ∃ A B C D,
      Reduces O (a/R) A ∧ Reduces O (b/R) B ∧ Reduces O (c/R) C ∧ Reduces O (d/R) D ∧
      (A≠0 ∨ B≠0 ∨ C≠0 ∨ D≠0) := by
  obtain ⟨r,nr,pr,hc,hd⟩ := choose2 O c d nd
  obtain ⟨s,ns,ps,hb,hr⟩ := choose2 O b r nr
  obtain ⟨R,n,p,ha,hs⟩ := choose2 O a s ns
  have b1 := transDominates hb hs ns
  have r1 := transDominates hr hs ns
  have c1 := transDominates hc r1 nr
  have d1 := transDominates hd r1 nr
  obtain ⟨A,u⟩ := reducesSelf ha
  obtain ⟨B,v⟩ := reducesSelf b1
  obtain ⟨C,w⟩ := reducesSelf c1
  obtain ⟨D,z⟩ := reducesSelf d1
  have main : R=a ∨ R=b ∨ R=c ∨ R=d := by
    rcases p with e|e
    · exact Or.inl e
    rw [e]
    right
    rcases ps with f|f
    · exact Or.inl f
    rw [f]
    exact Or.inr pr
  refine ⟨R,n,by rcases main with rfl|rfl|rfl|rfl <;> assumption,A,B,C,D,u,v,w,z,?_⟩
  exact main.imp (fun h => nzPrincipal h n u) (Or.imp (fun h => nzPrincipal h n v)
    (Or.imp (fun h => nzPrincipal h n w) (fun h => nzPrincipal h n z)))

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
