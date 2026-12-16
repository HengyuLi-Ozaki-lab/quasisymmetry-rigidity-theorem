import QuadAJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAJ
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem select {x0 x1 x2 x3 x4 x5 x6 x7 : K} (ne : x7≠0) :
    ∃ (ρ : K) (A R D H F G Z E : ResidueField O),
      Reduces O (ρ*x0) A ∧
      Reduces O (ρ*x1) R ∧
      Reduces O (ρ*x2) D ∧
      Reduces O (ρ*x3) H ∧
      Reduces O (ρ*x4) F ∧
      Reduces O (ρ*x5) G ∧
      Reduces O (ρ*x6) Z ∧
      Reduces O (ρ*x7) E ∧
      (A=0 → R=0 → D=0 → H=0 → F=0 → G=0 → Z=0 → E=0 → False) := by
  classical
  let S : Finset K := {x0,x1,x2,x3,x4,x5,x6,x7}
  obtain ⟨r,mem,nr,dom⟩ := scale138 (O:=O) S ⟨x7,by simp [S],ne⟩
  have red (x : K) (mx : x∈S) : ∃ v, Reduces O (r⁻¹*x) v := by
    rw [←div_eq_inv_mul]
    exact ⟨_,Reduces.self (⟨_,dom x mx⟩ : O)⟩
  obtain ⟨A,rA⟩ := red x0 (by simp [S])
  obtain ⟨R,rR⟩ := red x1 (by simp [S])
  obtain ⟨D,rD⟩ := red x2 (by simp [S])
  obtain ⟨H,rH⟩ := red x3 (by simp [S])
  obtain ⟨F,rF⟩ := red x4 (by simp [S])
  obtain ⟨G,rG⟩ := red x5 (by simp [S])
  obtain ⟨Z,rZ⟩ := red x6 (by simp [S])
  obtain ⟨E,rE⟩ := red x7 (by simp [S])
  refine ⟨r⁻¹,A,R,D,H,F,G,Z,E,rA,rR,rD,rH,rF,rG,rZ,rE,?_⟩
  intro zA zR zD zH zF zG zZ zE
  have rr : Reduces O (r⁻¹*r) 1 := by rw [inv_mul_cancel₀ nr];exact Reduces.one O
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at mem
  apply one_ne_zero (α:=ResidueField O)
  rcases mem with e|e|e|e|e|e|e|e
  · rw [e] at rr rA
    exact (rr.unique rA).trans zA
  · rw [e] at rr rR
    exact (rr.unique rR).trans zR
  · rw [e] at rr rD
    exact (rr.unique rD).trans zD
  · rw [e] at rr rH
    exact (rr.unique rH).trans zH
  · rw [e] at rr rF
    exact (rr.unique rF).trans zF
  · rw [e] at rr rG
    exact (rr.unique rG).trans zG
  · rw [e] at rr rZ
    exact (rr.unique rZ).trans zZ
  · rw [e] at rr rE
    exact (rr.unique rE).trans zE

theorem slopeU {uu vv tt ww jj : K} {E Z w j t R : ResidueField O} (co : ConstantsIn O)
    (ee : Reduces O (ρ*η^2) E) (re : Reduces O η 0)
    (rs : Reduces O (jj + tt/2 - 7*ww/2) (j + t/2 - 7*w/2))
    (rr : Reduces O (ρ*((2*uu^2 + 4*uu*vv + vv^2 - 2)-η*(jj + tt/2 - 7*ww/2))) R)
    (zz : Reduces O (ρ*(η*vv)) Z)
    (ru : Reduces O uu 1) (rv : Reduces O vv 0) :
    Lin O (ρ*η) uu 1 1 (E*j/4 + E*t/8 - 7*E*w/8 - Z) ∧ Lin O (ρ*η) vv 0 0 Z := by
  letI : CharZero (ResidueField O) := co.characteristic
  have c : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have d : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have v := c.mul (ru.add (Reduces.one O))
  have nk : 2*(1+1:ResidueField O)≠0 := by norm_num
  have nk' := v.nonzero nk
  refine ⟨⟨ru,Reduces.one O,?_⟩,⟨rv,Reduces.zero O,by rwa [sub_zero,mul_assoc]⟩⟩
  have x := ((((rr.mul re).add (ee.mul rs)).sub ((d.mul ru).mul zz)).sub (zz.mul rv)).div v nk
  convert x using 1
  · apply (eq_div_iff nk').mpr
    ring
  · ring

end QSR.Integration.Ord.AxisField.Lower.CrossAJ
