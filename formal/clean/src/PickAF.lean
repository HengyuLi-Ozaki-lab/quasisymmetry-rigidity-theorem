import MultAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAF
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem pick {x1 x2 x3 y0 y1 y2 y3 ss : K} {s : ResidueField O}
    (co : ConstantsIn O) (ns : s≠0) (ne : η≠0) (rs : Reduces O ss s)
    (rP : Reduces O x1 (2/3))
    (rN : Reduces O x2 (8/9))
    (rJ : Reduces O x3 (16/9))
    (ry : Reduces O y0 (s))
    (rv : Reduces O y1 (2*s/3))
    (rg : Reduces O y2 (8*s/9))
    (ri : Reduces O y3 (16*s/9))
    (re : Reduces O η (0)) :
    ∃ (ρ : K) (A B C D H F G L : ResidueField O),
      Lin O ρ x1 (2/3) (2/3) A ∧
      Lin O ρ x2 (8/9) (8/9) D ∧
      Lin O ρ x3 (16/9) (16/9) F ∧
      Lin O ρ y0 (ss) (s) (s*B) ∧
      Lin O ρ y1 (2*ss/3) (2*s/3) (s*C) ∧
      Lin O ρ y2 (8*ss/9) (8*s/9) (s*H) ∧
      Lin O ρ y3 (16*ss/9) (16*s/9) (s*G) ∧
      Lin O ρ η (0) (0) L ∧
      (A=0 → B=0 → C=0 → D=0 → H=0 → F=0 → G=0 → L=0 → False) := by
  classical
  letI : CharZero (ResidueField O) := co.characteristic
  let S : Finset K := {x1-(2/3),x2-(8/9),x3-(16/9),y0-(ss),y1-(2*ss/3),y2-(8*ss/9),y3-(16*ss/9),η-(0)}
  obtain ⟨r,mem,nr,dom⟩ := scale138 (O:=O) S ⟨η,by simp [S],ne⟩
  have red {x y : K} {v : ResidueField O} (rx : Reduces O x v) (ry : Reduces O y v)
      (mz : x-y∈S) : ∃ a, Lin O r⁻¹ x y v a := by
    have z := Reduces.self (⟨_,dom _ mz⟩ : O)
    refine ⟨residue O (⟨_,dom _ mz⟩ : O),rx,ry,?_⟩
    rw [← div_eq_inv_mul]
    exact z
  have n2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have n3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have n8 : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have n9 : Reduces O 9 9 := by simpa only [map_ofNat] using co.specialize (9:ℂ)
  have n16 : Reduces O 16 16 := by simpa only [map_ofNat] using co.specialize (16:ℂ)
  obtain ⟨A,lP⟩ := red rP ((n2).div n3 (by norm_num)) (by simp [S])
  obtain ⟨D,lN⟩ := red rN ((n8).div n9 (by norm_num)) (by simp [S])
  obtain ⟨F,lJ⟩ := red rJ ((n16).div n9 (by norm_num)) (by simp [S])
  obtain ⟨B,ly⟩ := red ry (rs) (by simp [S])
  obtain ⟨C,lv⟩ := red rv ((n2.mul rs).div n3 (by norm_num)) (by simp [S])
  obtain ⟨H,lg⟩ := red rg ((n8.mul rs).div n9 (by norm_num)) (by simp [S])
  obtain ⟨G,li⟩ := red ri ((n16.mul rs).div n9 (by norm_num)) (by simp [S])
  obtain ⟨L,le⟩ := red re (Reduces.zero O) (by simp [S])
  refine ⟨r⁻¹,A,B/s,C/s,D,H/s,F,G/s,L,lP,lN,lJ,?_,?_,?_,?_,le,?_⟩
  · rwa [mul_div_cancel₀ _ ns]
  · rwa [mul_div_cancel₀ _ ns]
  · rwa [mul_div_cancel₀ _ ns]
  · rwa [mul_div_cancel₀ _ ns]
  intro za zb zc zd zh zf zg zl
  replace zb := (div_eq_zero_iff.mp zb).resolve_right ns
  replace zc := (div_eq_zero_iff.mp zc).resolve_right ns
  replace zh := (div_eq_zero_iff.mp zh).resolve_right ns
  replace zg := (div_eq_zero_iff.mp zg).resolve_right ns
  have rr : Reduces O (r⁻¹*r) 1 := by rw [inv_mul_cancel₀ nr];exact Reduces.one O
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at mem
  apply one_ne_zero (α:=ResidueField O)
  rcases mem with e|e|e|e|e|e|e|e
  · have z := lP.step
    rw [← e] at z
    rw [rr.unique z,za]
  · have z := lN.step
    rw [← e] at z
    rw [rr.unique z,zd]
  · have z := lJ.step
    rw [← e] at z
    rw [rr.unique z,zf]
  · have z := ly.step
    rw [← e] at z
    rw [rr.unique z,zb]
  · have z := lv.step
    rw [← e] at z
    rw [rr.unique z,zc]
  · have z := lg.step
    rw [← e] at z
    rw [rr.unique z,zh]
  · have z := li.step
    rw [← e] at z
    rw [rr.unique z,zg]
  · have z := le.step
    rw [← e] at z
    rw [rr.unique z,zl]

end QSR.Integration.Ord.AxisField.Lower.CrossAF
