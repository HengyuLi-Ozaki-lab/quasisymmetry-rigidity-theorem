import FacesBB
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

/-- The core coordinate is held fixed. Parameters are X, Δx, Δh and Δα. -/
noncomputable def seat (j : ℕ) : Form65 := if j<2 then .atom 0 else .lit 0
noncomputable def off (j : ℕ) : Form65 :=
  if j=0 then .atom 1 else if j=2 then .atom 2 else if j=3 then .atom 3 else .lit 0
noncomputable def tangent : Form65 → Form65 :=
  @Form65.rec (fun _ => Form65) (fun _ => .lit 0) off
    (fun _ _ x y => .add x y)
    (fun p q x y => .add (.mul x (mapForm seat q)) (.mul (mapForm seat p) y))

variable {O : ValuationSubring K} {σ τ : ℕ → K} {θ : K}
variable {X U Z A : ResidueField O}

theorem slope (co : ConstantsIn O) (v : ℕ → ResidueField O)
    (input : ∀ j, Reduces O (σ j) ((seat j).eval v) ∧ Reduces O (τ j) ((seat j).eval v) ∧
      Reduces O ((σ j-τ j)/θ) ((off j).eval v))
    (p : Form65) :
    Reduces O (p.eval σ) ((mapForm seat p).eval v) ∧
    Reduces O (p.eval τ) ((mapForm seat p).eval v) ∧
    Reduces O ((p.eval σ-p.eval τ)/θ) ((tangent p).eval v) := by
  induction p with
  | lit z =>
    have r : Reduces O (z:K) (z:ResidueField O) := by simpa only [map_intCast] using co.specialize (z:ℂ)
    refine ⟨r,r,?_⟩
    change Reduces O (((z:K)-z)/θ) ((0:ℤ):ResidueField O)
    rw [sub_self,zero_div,Int.cast_zero]
    exact Reduces.zero O
  | atom j => exact input j
  | add p q a b =>
    refine ⟨a.1.add b.1,a.2.1.add b.2.1,?_⟩
    rw [add_evalBB,add_evalBB,add_sub_add_comm,add_div]
    exact a.2.2.add b.2.2
  | mul p q a b =>
    refine ⟨a.1.mul b.1,a.2.1.mul b.2.1,?_⟩
    rw [mul_evalBB,mul_evalBB,
        show p.eval σ*q.eval σ-p.eval τ*q.eval τ=(p.eval σ-p.eval τ)*q.eval σ+
          p.eval τ*(q.eval σ-q.eval τ) by ring,add_div,←div_mul_eq_mul_div,mul_div_assoc]
    exact (a.2.2.mul b.1).add (a.2.1.mul b.2.2)

theorem lens {x y z a : K}
    (rx : Reduces O x X) (ry : Reduces O y X) (rz : Reduces O z 0) (ra : Reduces O a 0)
    (du : Reduces O ((x-y)/θ) U) (dz : Reduces O (z/θ) Z) (da : Reduces O (a/θ) A) :
    ∀ j, Reduces O (varsBB x y z a j) ((seat j).eval (varsBB X U Z A)) ∧
    Reduces O (varsBB y y 0 0 j) ((seat j).eval (varsBB X U Z A)) ∧
    Reduces O ((varsBB x y z a j-varsBB y y 0 0 j)/θ) ((off j).eval (varsBB X U Z A)) := by
  intro j
  have z0 := Reduces.zero O
  by_cases h : j<4
  · interval_cases j
    · exact ⟨rx,ry,du⟩
    · refine ⟨ry,ry,?_⟩
      change Reduces O ((y-y)/θ) ((0:ℤ):ResidueField O)
      rw [sub_self,zero_div,Int.cast_zero]
      exact z0
    · change Reduces O z ((0:ℤ):ResidueField O) ∧ Reduces O 0 ((0:ℤ):ResidueField O) ∧
        Reduces O ((z-0)/θ) Z
      rw [Int.cast_zero,sub_zero]
      exact ⟨rz,z0,dz⟩
    · change Reduces O a ((0:ℤ):ResidueField O) ∧ Reduces O 0 ((0:ℤ):ResidueField O) ∧
        Reduces O ((a-0)/θ) A
      rw [Int.cast_zero,sub_zero]
      exact ⟨ra,z0,da⟩
  · have h₀ : j≠0 := by omega
    have h₁ : j≠1 := by omega
    have h₂ : j≠2 := by omega
    have h₃ : j≠3 := by omega
    have hs : ¬j<2 := by omega
    simp only [varsBB,seat,off,h₀,h₁,h₂,h₃,hs,if_false,lit_evalBB,Int.cast_zero,sub_self,zero_div]
    exact ⟨z0,z0,z0⟩

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
