import CoeffsBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

variable {O : ValuationSubring K} {ρ C : K} {τ : ℕ → K}

noncomputable def degBB (j : ℕ) : ℕ := if j<2 then 1 else 2

noncomputable def massBB : Form65 → ℕ :=
  @Form65.rec (fun _ => ℕ) (fun _ => 0) degBB
    (fun _ _ x _ => x) (fun _ _ x y => x+y)

noncomputable def pureBB : Form65 → Bool :=
  @Form65.rec (fun _ => Bool) (fun _ => true) (fun _ => true)
    (fun p q x y => x && y && decide (massBB p=massBB q))
    (fun _ _ x y => x && y)

theorem homogeneousBB (x y z a ρ : K) (p : Form65) (h : pureBB p=true) :
    p.eval (varsBB x y z a) / ρ^massBB p =
      p.eval (varsBB (x/ρ) (y/ρ) (z/ρ^2) (a/ρ^2)) := by
  induction p with
  | lit n =>
    change (n:K)/ρ^0=(n:K)
    rw [pow_zero,div_one]
  | atom j =>
    change varsBB x y z a j/ρ^degBB j=varsBB (x/ρ) (y/ρ) (z/ρ^2) (a/ρ^2) j
    unfold varsBB degBB
    split_ifs <;> first | rfl | omega | rw [pow_one] | rw [zero_div]
  | add g q u v =>
    obtain ⟨t,d⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp t
    have s : massBB g=massBB q := of_decide_eq_true d
    change (g.eval (varsBB x y z a)+q.eval (varsBB x y z a))/ρ^massBB g=_
    rw [add_div,u i,s,v j]
    rfl
  | mul g q u v =>
    obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp h
    change (g.eval (varsBB x y z a)*q.eval (varsBB x y z a))/ρ^(massBB g+massBB q)=_
    rw [pow_add,←div_mul_div_comm,u i,v j]
    rfl

theorem initialMove (co : ConstantsIn O)
    {x y z a : K} {X Y Z A : ResidueField O}
    (u : Reduces O x X) (v : Reduces O y Y)
    (w : Reduces O z Z) (b : Reduces O a A) (p : Form65) :
    Reduces O (p.eval (varsBB x y z a)) (p.eval (varsBB X Y Z A)) := by
  induction p with
  | lit n =>
    change Reduces O (n:K) (n:ResidueField O)
    simpa only [map_intCast] using co.specialize (n:ℂ)
  | atom j =>
    change Reduces O (varsBB x y z a j) (varsBB X Y Z A j)
    unfold varsBB
    split_ifs <;> first | exact u | exact v | exact w | exact b | exact Reduces.zero O
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

noncomputable def pullBB (j : ℕ) : Form65 :=
  if j=0 then .atom 10 else
  if j=1 then .mul (.mul (.mul (.atom 2) (.atom 0)) (.atom 14)) (.atom 13) else
  if j=2 then .atom 12 else
  if j=3 then .mul (.atom 9) (.atom 14) else .lit 0

noncomputable def coreBB (τ : ℕ → K) := τ 2*τ 0*τ 14*τ 13

theorem pullBB_eval (τ : ℕ → K) :
    (fun j => (pullBB j).eval τ)=varsBB (τ 10) (coreBB τ) (τ 12) (τ 9*τ 14) := by
  funext j
  dsimp only [pullBB,varsBB]
  split_ifs <;> rfl

noncomputable def dblBB (j : ℕ) := 2*wt j

theorem squareFrame (c : Stage O (ρ^2) τ) (nr : ρ≠0) (sr : Reduces O ρ 0) :
    Frame O τ dblBB 9 (τ 9/ρ^2) ρ := by
  refine ⟨nr,c.frame.nc,c.frame.ic,sr,c.frame.sq,?_⟩
  intro j h
  rw [dblBB,pow_mul]
  exact c.frame.bound j h

theorem profileBB (c : Frame O τ dblBB 9 C ρ) (co : ConstantsIn O)
    {X Y Z A : ResidueField O}
    (u : Reduces O (τ 10/ρ) X) (v : Reduces O (coreBB τ/ρ) Y)
    (w : Reduces O (τ 12/ρ^2) Z) (b : Reduces O ((τ 9*τ 14)/ρ^2) A)
    {p f : Form65} {j : ℕ}
    (hf : Tiny134 O ((ρ^2)^4) (f.eval τ))
    (hd : j ≤ 8) (hp : pureBB p=true ∧ massBB p=j)
    (ht : check dblBB 9 0 j (subHW1j f (mapForm pullBB p))=true) :
    p.eval (varsBB X Y Z A)=0 := by
  have e := c.sound ht
  rw [pow_zero,one_mul,subHW1j_eval,evalMap,pullBB_eval] at e
  obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le hd
  have d : Tiny134 O (ρ^j) (f.eval τ) := by
    rw [←pow_mul,show 2*4=8 from rfl,ek,add_comm,pow_add] at hf
    exact hf.drop (O.pow_mem (as_member c.sr) k) (pow_ne_zero _ c.nr)
  have q := d.right140 e
  unfold Tiny134 at q
  rw [←hp.2,homogeneousBB _ _ _ _ _ p hp.1] at q
  exact (initialMove co u v w b p).unique q

end QSR.Integration.Ord.AxisField.Lower.OriginAS
