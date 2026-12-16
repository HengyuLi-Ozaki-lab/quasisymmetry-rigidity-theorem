import Small113
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000

variable {O : ValuationSubring K} {E T G V ρ σ : K} {t g : ResidueField O}

private theorem diff113 (ne : E ≠ 0) (rate : ρ*δ E=(1-(V-1))*E) :
    let L := G+2*T
    let Q := G*T*L/E
    let X := (2*(ρ*δ T-T))/E
    let Y := (ρ*δ G-G)/E
    2*((ρ*δ Q-Q)/E)=2*(V*G/E)*(T*L/E)+2*Y*(T*L/E)+X*(G*L/E)+2*(Y+X)*(G*T/E) := by
  intro L Q X Y
  have d2 : δ (2:K) = 0 := derivative_numeral δ 2
  have dq : ρ*δ Q=(ρ*δ (G*T*L))/E-(2-V)*Q := by
    unfold Q
    rw [deriv_div δ _ _ ne,← mul_div_assoc,mul_sub,← mul_assoc,mul_left_comm ρ (G*T*L),rate]
    field_simp [ne]
    ring
  rw [dq]
  unfold Q L X Y
  simp only [map_add,Derivation.leibniz,smul_eq_mul,d2]
  ring

theorem defect113 (co : ConstantsIn O)
    (ns : σ ≠ 0) (tiny : Reduces O (σ^2/E) 0)
    (st : Reduces O (T/σ) t) (sg : Reduces O (G/σ) g)
    (rv : Reduces O V 0) (rt : Reduces O T 0) (rg : Reduces O G 0)
    (sol : Solved102 O ρ E T V G 0 0 0)
    (ne : E ≠ 0) (rate : ρ*δ E=(1-(V-1))*E) :
    let Q := G*T*(G+2*T)/E
    let R := Q+11*G+32*T-13*E
    Reduces O ((ρ*δ Q-Q)/E) 0 ∧ Reduces O ((ρ*δ R-R)/E) 3 := by
  intro Q R
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have one := Reduces.one O
  obtain ⟨x,y,v⟩ := small113 co ns tiny st sg rv rt rg sol
  have r := sg.add (two.mul st)
  have l : Reduces O ((G+2*T)/σ) (g+2*t) := by convert r using 1; ring
  have a := prod113 ns tiny st l
  have b := prod113 ns tiny sg l
  have c := prod113 ns tiny sg st
  have dq : Reduces O ((ρ*δ Q-Q)/E) 0 := by
    have z := ((((two.mul v).mul a).add ((two.mul y).mul a)).add (x.mul b)).add
      ((two.mul (y.add x)).mul c)
    have u := diff113 (T:=T) (G:=G) ne rate
    dsimp only at u
    rw [← u] at z
    simp only [mul_zero,zero_add] at z
    have z1 := z.div two two_ne_zero
    rw [mul_div_cancel_left₀ _ two_ne_zero,zero_div] at z1
    exact z1
  have de : Reduces O ((ρ*δ E-E)/E) 1 := by
    rw [rate,sub_div,mul_div_cancel_right₀ _ ne,div_self ne]
    convert (one.sub (rv.sub one)).sub one using 1
    ring
  have a11 : Reduces O 11 11 := by simpa only [map_ofNat] using co.specialize (11:ℂ)
  have a16 : Reduces O 16 16 := by simpa only [map_ofNat] using co.specialize (16:ℂ)
  have a13 : Reduces O 13 13 := by simpa only [map_ofNat] using co.specialize (13:ℂ)
  refine ⟨dq,?_⟩
  unfold R
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,
    show δ 11=0 from derivative_numeral δ 11,show δ 32=0 from derivative_numeral δ 32,
    show δ 13=0 from derivative_numeral δ 13]
  convert ((dq.add (a11.mul y)).add (a16.mul x)).sub (a13.mul de) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower

