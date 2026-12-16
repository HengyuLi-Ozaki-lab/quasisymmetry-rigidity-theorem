import PairedBH
import OuterBI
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


open CutBB
variable {n j k : ℕ} {P F : Form65} {t : Tape}
theorem Coupled.pulled (a₀ : Coupled O ρ θ σ τ)
    (test : ZeroBE.verify n j k P F t=true) :
    let z := (t.read n).body
    Matched O θ (ρ^j) (P.eval σ-F.eval σ*z.meaning σ) (P.eval τ-F.eval τ*z.meaning τ) ∧
    Tiny134 O (θ*ρ^n) ((t.exact.eval σ-z.meaning σ)-(t.exact.eval τ-z.meaning τ)) ∧
    Tiny134 O (ρ^n) (t.exact.eval τ-z.meaning τ) := by
  intro z
  have c := a₀.close
  simp only [ZeroBE.verify,Bool.and_eq_true_iff,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨a,b⟩,u⟩,d⟩,ok⟩ := test
  obtain ⟨v,cap⟩ := c.last.eval t u
  refine ⟨?_,c.read t u,v⟩
  have eq (χ : ℕ → K) :
      (outer n P F t).meaning χ=P.eval χ-F.eval χ*z.meaning χ := by
    obtain ⟨e,m⟩ := Raw.fast_spec χ (Form65.code_spec χ F b).2.1 cap d
    obtain ⟨e',_⟩ := Raw.times_spec χ good_zero (-1) m (by rw [zero_add];exact d)
    rw [outer,Raw.plus_spec,e',e,Int.cast_neg,Int.cast_one,value_zero,mul_one,neg_one_mul,
      ←sub_eq_add_neg,form_code131 _ _ a,form_code131 _ _ b]
  have high (m : ℕ) (t : 2*j < cost63 dblBB m 36) : j<cost63 wt m 36 := by
    have e : cost63 dblBB m 36=2*cost63 wt m 36 := by
      rw [cost_sumx,cost_sumx,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
    rw [e] at t
    omega
  have full := c.discard high k (outer n P F t)
  have low := a₀.frame.discard k j (outer n P F t)
  have emp : imag131 (keep dblBB 9 k j (outer n P F t))=.nil := by
    cases e : imag131 (keep dblBB 9 k j (outer n P F t)) with
    | nil => rfl
    | node => rw [e] at ok;exact False.elim (Bool.false_ne_true ok)
  rw [←imag_spec131 c.sq (keep dblBB 9 k j (outer n P F t)),
     ←imag_spec131 c.sq' (keep dblBB 9 k j (outer n P F t)),emp,eq,eq] at full
  change Tiny134 O _ (((P.eval σ-F.eval σ*z.meaning σ)-0)-
    ((P.eval τ-F.eval τ*z.meaning τ)-0)) at full
  rw [sub_zero,sub_zero,one_pow,one_mul] at full
  rw [←imag_spec131 c.sq' (keep dblBB 9 k j (outer n P F t)),emp,eq] at low
  change Tiny134 O ((1:K)^k*ρ^j) ((P.eval τ-F.eval τ*z.meaning τ)-0) at low
  rw [sub_zero,one_pow,one_mul] at low
  exact ⟨full,low⟩


theorem Coupled.outer (a : Coupled O ρ θ σ τ)
    (test : ZeroBE.verify 9 11 1 P F t=true)
    (f : Near O θ (F.eval σ/ρ^2) (F.eval τ/ρ^2)) :
    Matched O θ (ρ^11) (P.eval σ-F.eval σ*t.exact.eval σ)
      (P.eval τ-F.eval τ*t.exact.eval τ) := by
  obtain ⟨p,q,s⟩ := a.pulled test
  let z := (t.read 9).body
  have l := f.mix q s
  have r := s.mul f.right
  unfold Tiny134 at r
  rw [div_mul_eq_mul_div,div_div,←pow_add] at r
  rw [←pow_add] at l
  have m : Matched O θ (ρ^11) (F.eval σ*(t.exact.eval σ-z.meaning σ))
      (F.eval τ*(t.exact.eval τ-z.meaning τ)) := ⟨l,r⟩
  convert p.sub m using 1 <;> dsimp only [z] <;> ring

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
