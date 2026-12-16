import LiftBJ
import BandBJ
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

variable {O : ValuationSubring K} {σ ω : ℕ → K} {ρ θ : K}

noncomputable def adjust (σ : ℕ → K) (ρ θ : K) (j : ℕ) :=
  let R := 2*coreBB σ
  if j=9 then σ 9/(R*ρ)/θ
  else if j=10 then (ρ-R)/R/θ
  else if j=11 then (σ 11+R^2)/R^2/θ
  else if j=12 then σ 12/R^2/θ
  else if j=18 then θ
  else σ j

theorem Band.balance (e : Band O σ ρ θ) : Reduces O (2*coreBB σ/ρ) 1 := by
  have b := smulW1f e.st e.u
  rw [mul_div_cancel₀ _ e.nt,sub_div,div_self e.nr] at b
  have k := b.add (Reduces.one O)
  rwa [sub_add_cancel,zero_add] at k

theorem Band.revbalance (e : Band O σ ρ θ) : Reduces O (ρ/(2*coreBB σ)) 1 := by
  have h := e.balance.inv one_ne_zero
  rwa [inv_div,inv_one] at h

theorem Band.ncore (e : Band O σ ρ θ) : 2*coreBB σ≠0 :=
  (div_ne_zero_iff.mp (e.balance.nonzero one_ne_zero)).1

theorem RingChange {R : K} (nt : θ≠0) (nr : ρ≠0) (nc : R≠0)
    (B C : K) :
    B/ρ^2/θ = B/(R*ρ)/θ*(R/ρ) ∧
    B/ρ^2/θ = B/R^2/θ*(R/ρ)^2 ∧
    (R-ρ)/ρ/θ = (ρ-R)/R/θ*(-(R/ρ)) ∧
    (C+ρ^2)/ρ^2/θ = (C+R^2)/R^2/θ*(R/ρ)^2 + ((ρ-R)/R/θ)*(R/ρ)*(1+R/ρ) := by
  refine ⟨by field_simp <;> ring,by field_simp <;> ring,by field_simp <;> ring,?_⟩
  rw [show (C+R^2)/R^2/θ*(R/ρ)^2=(C+R^2)/ρ^2/θ by field_simp <;> ring,
      show ((ρ-R)/R/θ)*(R/ρ)*(1+R/ρ)=(ρ^2-R^2)/ρ^2/θ by field_simp <;> ring]
  rw [←add_div,←add_div]
  ring

theorem Band.bounded (e : Band O σ ρ θ) (c : Stage O (ρ^2) σ) :
    ∀ j, adjust σ ρ θ j∈O := by
  let R := 2*coreBB σ
  have h : R≠0 := e.ncore
  have b : ρ/R∈O := as_member e.revbalance
  have d : R/ρ∈O := as_member e.balance
  intro j
  unfold adjust; dsimp only
  split
  · convert O.toSubring.mul_mem e.a b using 1
    change σ 9/(R*ρ)/θ=σ 9/ρ^2/θ*(ρ/R)
    field_simp [e.nt,e.nr] <;> ring
  split
  · convert O.toSubring.mul_mem e.u (O.toSubring.neg_mem b) using 1
    change (ρ-R)/R/θ=(R-ρ)/ρ/θ*(-(ρ/R))
    field_simp [e.nt,e.nr]
    <;> ring
  split
  · have g := O.toSubring.add_mem e.y
      (O.toSubring.mul_mem e.u (O.toSubring.add_mem O.one_mem d))
    convert O.toSubring.mul_mem g (O.pow_mem b 2) using 1
    change (σ 11+R^2)/R^2/θ=((σ 11+ρ^2)/ρ^2/θ+(R-ρ)/ρ/θ*(1+R/ρ))*(ρ/R)^2
    rw [show (R-ρ)/ρ/θ*(1+R/ρ)=(R^2-ρ^2)/ρ^2/θ by field_simp [e.nt,e.nr] <;> ring,
      ←add_div,←add_div,show σ 11+ρ^2+(R^2-ρ^2)=σ 11+R^2 by ring]
    field_simp [e.nt,e.nr] <;> ring
  split
  · convert O.toSubring.mul_mem e.z (O.pow_mem b 2) using 1
    change σ 12/R^2/θ=σ 12/ρ^2/θ*(ρ/R)^2
    field_simp [e.nt,e.nr] <;> ring
  split
  · exact as_member e.st
  exact c.mem _

theorem Band.nontrivial (e : Band O σ ρ θ)
    (a : Reduces O (adjust σ ρ θ 9) 0)
    (x : Reduces O (adjust σ ρ θ 10) 0)
    (y : Reduces O (adjust σ ρ θ 11) 0)
    (z : Reduces O (adjust σ ρ θ 12) 0) : False := by
  let R := 2*coreBB σ
  have q := RingChange e.nt e.nr e.ncore (σ 9) (σ 11)
  have q' := RingChange e.nt e.nr e.ncore (σ 12) (σ 11)
  have r := as_member e.balance
  have imp (b : K) (u : Reduces O (b/θ) 0) (eq : θ=b) : False := by
    rw [←eq,div_self e.nt] at u
    exact one_ne_zero ((Reduces.one O).unique u)
  rcases e.max with h|h|h|h
  · apply imp _ _ h
    rw [q.1]
    exact smulW1f a r
  · apply imp _ _ h
    rw [q'.2.1]
    exact smulW1f z (O.pow_mem r 2)
  · apply imp _ _ h
    rw [q.2.2.1]
    exact smulW1f x (O.toSubring.neg_mem r)
  · apply imp _ _ h
    rw [q.2.2.2]
    have g := (smulW1f y (O.pow_mem r 2)).add
      (smulW1f (smulW1f x r) (O.toSubring.add_mem O.one_mem r))
    rw [zero_add] at g
    exact g

theorem Band.exact (e : Band O σ ρ θ) (j : ℕ) (hj : j≠18) :
    (liftII j).eval (adjust σ ρ θ)=σ j := by
  let R := 2*coreBB σ
  have r : rII.eval (adjust σ ρ θ)=R := by
    rw [rII,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat]
    rfl
  have h : R≠0 := e.ncore
  have shapeEQ : shape.eval (adjust σ ρ θ)=ρ/R := by
    rw [shape,add_evalHW1j,lit_evalHW1j,mul_evalHW1j,Int.cast_one]
    change 1+θ*((ρ-R)/R/θ)=ρ/R
    rw [mul_div_cancel₀ _ e.nt]
    field_simp
    <;> ring
  by_cases h9 : j=9
  · subst j
    simp only [liftII,show ¬9=10 by decide,show ¬9=11 by decide,show ¬9=12 by decide,if_true,
      if_false,mul_evalHW1j,powHW1j_eval,r,shapeEQ]
    change R^2*(θ*(σ 9/(R*ρ)/θ))*(ρ/R)=σ 9
    rw [mul_div_cancel₀ _ e.nt]
    field_simp [e.nr] <;> ring
  by_cases h10 : j=10
  · subst j
    simp only [liftII,if_true,mul_evalHW1j,r,shapeEQ,e.base,mul_div_cancel₀ _ h]
  by_cases h11 : j=11
  · subst j
    simp only [liftII,show ¬11=10 by decide,if_false,if_true,mul_evalHW1j,add_evalHW1j,
      powHW1j_eval,lit_evalHW1j,r,Int.cast_neg,Int.cast_one]
    change R^2*(θ*((σ 11+R^2)/R^2/θ)+ -1)=σ 11
    rw [mul_div_cancel₀ _ e.nt]
    field_simp
    <;> ring
  by_cases h12 : j=12
  · subst j
    simp only [liftII,show ¬12=10 by decide,show ¬12=11 by decide,if_false,if_true,
      powHW1j_eval,mul_evalHW1j,r]
    change R^2*(θ*(σ 12/R^2/θ))=σ 12
    rw [mul_div_cancel₀ _ e.nt,mul_div_cancel₀ _ (pow_ne_zero _ h)]
  simp only [liftII,h9,h10,h11,h12,hj,if_false,atom_evalHW1j,adjust]

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
