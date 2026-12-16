import Common2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 110000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η x y b ρ : K}
variable {X₀ p w t : ResidueField O}

theorem scaledPair2j (g : Tangent69 h O η) (mx : x∈intrinsic h)
    (rx : Reduces O (ρ⁻¹*x) X₀) :
    ∃ d, Reduces O (ρ⁻¹*(η*δ x)) d ∧ Pair74 h O η ρ⁻¹ X₀ d := by
  have r : ρ⁻¹*(η*δ x)∈O := by
    rw [←mul_assoc]
    simpa only [pow_one] using mult_jet70 h g mx (as_member rx) 1
  have a := Reduces.self (⟨_,r⟩ : O)
  exact ⟨_,a,x,mx,rx,by rw [mul_assoc]; exact a⟩

theorem dominant2j {O : ValuationSubring K} (g : Tangent69 h O η)
    (sx : Reduces O x 0) (sy : Reduces O y 0) (sb : Reduces O b 0) :
    ∃ (r : K) (X Y B E : ResidueField O), r≠0 ∧ Reduces O r 0 ∧
      Reduces O (r⁻¹*x) X ∧ Reduces O (r⁻¹*y) Y ∧ Reduces O (r⁻¹*b) B ∧
      Reduces O (r⁻¹*η) E ∧ ¬(X=0 ∧ Y=0 ∧ B=0 ∧ E=0) := by
  classical
  let S : Finset K := {x,y,b,η}
  obtain ⟨r,mem,ne,dom⟩ := scale138 (O:=O) S ⟨η,by simp [S],g.ne⟩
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
    · exact e.symm ▸ g.tiny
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

theorem ratesAJ2j (co : ConstantsIn O) {s : ℂ} (r : Remaining)
    (nt : t≠0) (dt : Pair74 h O η 1 t (t*(2-p))) :
    Pair74 h O η 1 (putConstant co s/t^2) (2*(p-2)*(putConstant co s/t^2)) ∧
    Pair74 h O η 1 (putConstant co (m.a:ℂ)*(7*putConstant co (m.lam:ℂ)-2*putConstant co (r.K₀:ℂ))/putConstant co s) 0 := by
  constructor
  · have u := divW1e (Pair74.cst (h:=h) co s) (dt.times dt) (mul_ne_zero nt nt)
    convert u using 1
    · rw [sq]
    · field_simp
      ring
  · have d := Pair74.cst (h:=h) (η:=η) co ((m.a:ℂ)*(7*(m.lam:ℂ)-2*(r.K₀:ℂ))/s)
    rwa [map_div₀,map_mul,map_sub,map_mul,map_mul,map_ofNat,map_ofNat] at d

end QSR.Integration.Ord.AxisField.Lower
