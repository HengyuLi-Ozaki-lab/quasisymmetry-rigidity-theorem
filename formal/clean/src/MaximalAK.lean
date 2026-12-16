import ProjectionAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}

theorem maximal {O : ValuationSubring K} {b : K} (nz : η≠0) (se : Reduces O η 0)
    (sx : Reduces O x 0) (sy : Reduces O y 0) (sb : Reduces O b 0) :
    ∃ (r : K) (X Y B E : ResidueField O), r≠0 ∧ Reduces O r 0 ∧
      Reduces O (r⁻¹*x) X ∧ Reduces O (r⁻¹*y) Y ∧ Reduces O (r⁻¹*b) B ∧
      Reduces O (r⁻¹*η) E ∧ ¬(X=0 ∧ Y=0 ∧ B=0 ∧ E=0) := by
  classical
  let S : Finset K := {x,y,b,η}
  obtain ⟨r,mem,ne,dom⟩ := scale138 (O:=O) S ⟨η,by simp [S],nz⟩
  have red (z : K) (mz : z∈S) : ∃ v, Reduces O (r⁻¹*z) v := by
    rw [←div_eq_inv_mul]
    exact ⟨_,Reduces.self (⟨_,dom z mz⟩ : O)⟩
  obtain ⟨X,rx⟩ := red x (by simp [S])
  obtain ⟨Y,ry⟩ := red y (by simp [S])
  obtain ⟨B,rb⟩ := red b (by simp [S])
  obtain ⟨E,re⟩ := red η (by simp [S])
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at mem
  have sr : Reduces O r 0 := by
    rcases mem with e|e|e|e
    · exact e.symm ▸ sx
    · exact e.symm ▸ sy
    · exact e.symm ▸ sb
    · exact e.symm ▸ se
  refine ⟨r,X,Y,B,E,ne,sr,rx,ry,rb,re,?_⟩
  rintro ⟨ex,ey,eb,ee⟩
  have rr : Reduces O (r⁻¹*r) 1 := by rw [inv_mul_cancel₀ ne]; exact Reduces.one O
  apply one_ne_zero (α:=ResidueField O)
  rcases mem with e|e|e|e
  · rw [e] at rx rr
    exact (rr.unique rx).trans ex
  · rw [e] at ry rr
    exact (rr.unique ry).trans ey
  · rw [e] at rb rr
    exact (rr.unique rb).trans eb
  · rw [e] at re rr
    exact (rr.unique re).trans ee

theorem scaled {y u : K} (nr : r≠0)
    (sy : Reduces O (N*r) U) (sx : Reduces O ((y-u)/r) A) :
    Reduces O (N*(y-u)) (U*A) := by
  have s := sy.mul sx
  rwa [mul_assoc,mul_comm r,div_mul_cancel₀ _ nr] at s

end QSR.Integration.Ord.AxisField.Lower.MixedAK
