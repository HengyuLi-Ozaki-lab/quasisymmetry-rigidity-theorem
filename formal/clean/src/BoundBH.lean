import QpointBH
import ScaledBH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}


variable {q B R U M A d : K}

theorem divided {n : ℕ} {r : ResidueField O} (t : Reduces O R r)
    (nt : r≠0) (m : B∈O) : B/R^n∈O :=
  as_member ((Reduces.self (⟨_,m⟩ : O)).div (t.pow n) (pow_ne_zero _ nt))

theorem solMem (a : q∈O) (b : B∈O) :
    solU q B∈O ∧ solM q B (solU q B)∈O := by
  have v : B-2*q*B+2*B^2-2*q*B^2∈O := by
    repeat' first | assumption | exact O.one_mem | exact O.zero_mem | exact ofNat_mem O.toSubring _ |
      apply O.toSubring.sub_mem | apply O.toSubring.add_mem | apply O.toSubring.neg_mem | apply O.pow_mem |
      apply O.toSubring.mul_mem
  have u : solU q B∈O :=
    O.toSubring.add_mem (O.toSubring.neg_mem (ofNat_mem _ 4)) (O.toSubring.mul_mem a v)
  exact ⟨u,O.toSubring.add_mem (O.toSubring.mul_mem (ofNat_mem _ 4) v) (O.pow_mem u 2)⟩

theorem smallForms (co : ConstantsIn O) {w : K} (iw : w∈O)
    (p : Param q B U M R d A) (i : q∈O) (b : B∈O) (u : U∈O) (m : M∈O)
    (r : Reduces O R 2) (h : d∈O) :
    (0-(1-4*A)/2-4*(q*R)*A)/(q*R)^2∈O ∧
    (zz (q^2*B) (2*q*B)/(q*R)^2-2*A+4*(q*R)*A^2+10*(q*R)*A*(1-4*A)*w)/(q*R)^2∈O ∧
    (vv (q^2*B) (2*q*B)/(q*R)^2+1+8*A-32*(q*R)*A^2)/(q*R)^2∈O := by
  letI : CharZero (ResidueField O) := co.characteristic
  have a := as_member r
  have n : (2:ResidueField O)≠0 := by norm_num
  rw [p.getP,p.zz,p.getZ,p.vv,p.getY]
  refine ⟨divided r n (constDiv co 2 (by decide) ?_),divided r n ?_,divided r n ?_⟩
  all_goals
    repeat' first | assumption | exact O.one_mem | exact O.zero_mem | exact ofNat_mem O.toSubring _ |
      apply O.toSubring.sub_mem | apply O.toSubring.add_mem | apply O.toSubring.neg_mem | apply O.pow_mem |
      apply O.toSubring.mul_mem

theorem shadowMem (co : ConstantsIn O) (hi : (half σ)⁻¹∈O) (i : ∀ j, σ j∈O) (nq : q≠0) (sq : Reduces O q 0)
    {t : ResidueField O} (rt : Reduces O (σ 14) t) (nt : t≠0) :
    Reduces O (slope (shadow σ q)) (1/4) ∧ ∀ j, decode (shadow σ q) j∈O := by
  let B := solB q
  let R := solR q B
  let A := slope (shadow σ q)
  obtain ⟨hp,hb⟩ := reduceB co sq
  have hr : Reduces O R 2 := reduceR co sq hb
  have nt0 := rt.nonzero nt
  have x : shadow σ q 10=q*R := (shadowX nt0 q).trans (expandR hp)
  have e : A=al q/(q*solR q (solB q))^2 := by dsimp only [A]; rw [slope,shadowA nt0,x]
  obtain ⟨pa,hA⟩ := makeParam co sq nq e
  have iq := as_member sq
  have ib : B∈O := as_member hb
  have id : B/2∈O := constDiv co 2 (by decide) ib
  obtain ⟨u,m⟩ := solMem iq ib
  have iw : σ 1/σ 14∈O :=
    as_member ((Reduces.self (⟨_,i 1⟩ : O)).div rt nt)
  obtain ⟨v,z,y⟩ := smallForms co iw pa iq ib u m hr id
  have aux : ∀ j, put σ q j∈O := by
    intro j
    unfold put
    split_ifs
    · rw [(b2 hp).1]
      exact as_member ((Reduces.self (⟨_,O.toSubring.mul_mem (O.pow_mem iq 2) ib⟩ : O)).div rt nt)
    · rw [(b2 hp).2]
      exact O.toSubring.mul_mem (O.toSubring.mul_mem (ofNat_mem _ 2) iq) ib
    · apply i
  refine ⟨hA,fun j => ?_⟩
  by_cases a : j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13
  · rcases a with rfl|rfl|rfl|rfl|rfl
    · exact as_member hA
    · rw [dc10,rad,x,half,←shadowBase _ _ 2 (by decide),←shadowBase _ _ 14 (by decide)]
      rw [div_eq_mul_inv]
      exact O.toSubring.mul_mem (O.toSubring.mul_mem iq (as_member hr)) hi
    · rw [dc11,projY,shadowY nt0,(b2 hp).1,(b2 hp).2,x]
      exact y
    · rw [dc12,projZ,shadowZ nt0,(b2 hp).1,(b2 hp).2,x,
        ←shadowBase _ _ 1 (by decide),←shadowBase _ _ 14 (by decide),mul_div_assoc _ (σ 1) (σ 14)]
      exact z
    · rw [dc13,projP,shadowBlank,mul_zero,zero_div,x]
      exact v
  by_cases g : 15≤j ∧ j≤17
  · exact tailBound σ q aux (as_member hA) j g.1 g.2
  have e0 : wt j=0 := by unfold wt;split_ifs <;> omega
  rw [decode_common _ _ e0,←shadowBase _ _ _ e0]
  exact i _

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
