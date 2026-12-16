import TapeBI
import OuterBB
import CompareBF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
namespace CornerBF
open CutBB
variable {O : ValuationSubring K} {θ ρ C x y u v : K} {σ τ : ℕ → K}
variable {n j i a b : ℕ} {p q : Raw}

variable {k : ℕ} {P F : Form65} {t : Tape}

theorem Window.pulled (c : Window O σ τ C ρ θ)
    (test : verify n j k P F t=true) :
    let z := (t.read n).body
    Tiny134 O (θ*(C^k*ρ^(2*j)))
      ((P.eval σ-F.eval σ*z.meaning σ)-(P.eval τ-F.eval τ*z.meaning τ)) ∧
    Tiny134 O (θ*ρ^n) ((t.exact.eval σ-z.meaning σ)-(t.exact.eval τ-z.meaning τ)) ∧
    Tiny134 O (ρ^n) (t.exact.eval τ-z.meaning τ) := by
  intro z
  simp only [verify,Bool.and_eq_true_iff,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨a,b⟩,u⟩,d⟩,ok⟩ := test
  obtain ⟨v,cap⟩ := c.last.eval t u
  refine ⟨?_,c.read t u,v⟩
  have eq (χ : ℕ → K) :
      (outer n P F t).meaning χ=P.eval χ-F.eval χ*z.meaning χ := by
    obtain ⟨e,m⟩ := Raw.fast_spec χ (Form65.code_spec χ F b).2.1 cap d
    obtain ⟨e',_⟩ := Raw.times_spec χ good_zero (-1) m (by rw [zero_add];exact d)
    rw [outer,Raw.plus_spec,e',e,Int.cast_neg,Int.cast_one,value_zero,mul_one,neg_one_mul,
      ←sub_eq_add_neg,form_code131 _ _ a,form_code131 _ _ b]
  have full := c.discard (ψ:=wt) (n:=j) (d:=2*j) (fun _ x => x) k (outer n P F t)
  have emp : imag131 (keep wt 9 k j (outer n P F t))=.nil := by
    cases e : imag131 (keep wt 9 k j (outer n P F t)) with
    | nil => rfl
    | node => rw [e] at ok;exact False.elim (Bool.false_ne_true ok)
  rw [←imag_spec131 c.sq (keep wt 9 k j (outer n P F t)),
     ←imag_spec131 c.sq' (keep wt 9 k j (outer n P F t)),emp,eq,eq] at full
  change Tiny134 O _ (((P.eval σ-F.eval σ*z.meaning σ)-0)-
    ((P.eval τ-F.eval τ*z.meaning τ)-0)) at full
  rwa [sub_zero,sub_zero] at full

theorem Near.mix {r s : K} (c : Near O θ (x/s) (u/s))
    (a : Tiny134 O (θ*r) (y-v)) (b : Tiny134 O r v) :
    Tiny134 O (θ*(s*r)) (x*y-u*v) := by
  have d := c.diff
  rw [←sub_div,div_right_comm,div_div] at d
  have z := a.mul c.left
  have w := b.mul d
  unfold Tiny134 at z w
  rw [div_mul_eq_mul_div,div_div,←mul_assoc,mul_comm s θ,mul_assoc] at z
  rw [div_mul_eq_mul_div,div_div,mul_assoc] at w
  rw [show x*y-u*v=x*(y-v)+(x-u)*v by ring]
  exact Tiny134.add z w

theorem Window.pullPower (c : Window O σ τ C ρ θ) (test : verify n j 1 P F t=true)
    (a : Near O θ (F.eval σ/(C*ρ^k)) (F.eval τ/(C*ρ^k)))
    (eq : k+n=2*j) :
    Tiny134 O (θ*(C*ρ^(2*j))) ((P.eval σ-F.eval σ*t.exact.eval σ)-
      (P.eval τ-F.eval τ*t.exact.eval τ)) := by
  obtain ⟨p,q,s⟩ := c.pulled test
  rw [pow_one] at p
  have w := a.mix q s
  rw [mul_assoc C,←pow_add,eq] at w
  convert p.sub w using 1
  ring

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
