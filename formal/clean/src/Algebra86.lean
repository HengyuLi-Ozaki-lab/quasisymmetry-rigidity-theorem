import Equations86
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] [CharZero F]
    {a b w d p c f q z r M N L T e i : F}

theorem leading86 (na : a ≠ 0)
    (u : Equations86 a b w d p (d^2+p^2) f q z r M N L T 0 1) :
    d^2+p^2=0 ∧ f=0 ∧ q=0 ∧ z=0 ∧ r=0 ∧ M=0 ∧ N=0 ∧ L=0 ∧ T=0 := by
  obtain ⟨P0,P1,P2,P3,H0,H1,H2,G0,G1,B0,B1⟩ := u
  unfold eval86P0 at P0
  unfold eval86P1 at P1
  unfold eval86P2 at P2
  unfold eval86P3 at P3
  unfold eval86H0 at H0
  unfold eval86H1 at H1
  unfold eval86H2 at H2
  unfold eval86G0 at G0
  unfold eval86G1 at G1
  unfold eval86B0 at B0
  unfold eval86B1 at B1
  have main : d^2+p^2=0 ∧ f=0 ∧ q=0 ∧ z=0 ∧ r=0 ∧ M=0 ∧ N=0 ∧ L=0 := by
    apply radial_top83
    · apply mul_left_injective₀ na;linear_combination P0
    · apply mul_left_injective₀ na;linear_combination P1
    · apply mul_left_injective₀ na;linear_combination P2
    · apply mul_left_injective₀ na;linear_combination P3
    · apply mul_left_injective₀ na;linear_combination H0
    · apply mul_left_injective₀ na;linear_combination H1
    · apply mul_left_injective₀ na;linear_combination G0
    · apply mul_left_injective₀ na;linear_combination B0
    · apply mul_left_injective₀ na;linear_combination B1
  obtain ⟨null,hf,hq,hz,hr,hM,hN,hL⟩ := main
  refine ⟨null,hf,hq,hz,hr,hM,hN,hL,?_⟩
  rw [hf,hq,hz,hr,hM,hN] at H2
  apply mul_left_injective₀ na
  linear_combination -H2 / 2

theorem slope86 (na : a ≠ 0) (ii : i^2 = -1) (np : p ≠ 0)
    (u : Equations86 a b w (i*p) p c f q z r M N L T (a*e) 0) :
    c=0 ∧ f=0 ∧ q=0 ∧ z=0 ∧ r=0 ∧ M=0 ∧ N=0 ∧ L=0 ∧ T=0 ∧ e=0 := by
  obtain ⟨P0,P1,P2,P3,H0,H1,H2,G0,G1,B0,B1⟩ := u
  have i3 : i^3= -i := by rw [pow_succ,ii];ring
  have i4 : i^4=1 := by rw [pow_succ,i3];linear_combination -ii
  unfold eval86P0 at P0
  unfold eval86P1 at P1
  unfold eval86P2 at P2
  unfold eval86P3 at P3
  unfold eval86H0 at H0
  unfold eval86H1 at H1
  unfold eval86H2 at H2
  unfold eval86G0 at G0
  unfold eval86G1 at G1
  unfold eval86B0 at B0
  unfold eval86B1 at B1
  have main : c=0 ∧ f=0 ∧ q=0 ∧ z=0 ∧ r=0 ∧ M=0 ∧ N=0 ∧ L=0 ∧ e=0 := by
    apply radial_slope83 ii np
    · apply mul_left_injective₀ na
      try simp only [mul_pow,ii,i3,i4,one_pow,zero_pow (by decide : 1 ≠ 0)] at P0
      linear_combination P0
    · apply mul_left_injective₀ na
      try simp only [mul_pow,ii,i3,i4,one_pow,zero_pow (by decide : 1 ≠ 0)] at P1
      linear_combination P1
    · apply mul_left_injective₀ na
      try simp only [mul_pow,ii,i3,i4,one_pow,zero_pow (by decide : 1 ≠ 0)] at P2
      linear_combination P2
    · apply mul_left_injective₀ na
      try simp only [mul_pow,ii,i3,i4,one_pow,zero_pow (by decide : 1 ≠ 0)] at P3
      linear_combination P3
    · apply mul_left_injective₀ na
      try simp only [mul_pow,ii,i3,i4,one_pow,zero_pow (by decide : 1 ≠ 0)] at H0
      linear_combination H0
    · apply mul_left_injective₀ na
      try simp only [mul_pow,ii,i3,i4,one_pow,zero_pow (by decide : 1 ≠ 0)] at G0
      linear_combination G0
    · apply mul_left_injective₀ na
      try simp only [mul_pow,ii,i3,i4,one_pow,zero_pow (by decide : 1 ≠ 0)] at G1
      linear_combination G1
    · apply mul_left_injective₀ na
      try simp only [mul_pow,ii,i3,i4,one_pow,zero_pow (by decide : 1 ≠ 0)] at B0
      linear_combination B0
    · apply mul_left_injective₀ na
      try simp only [mul_pow,ii,i3,i4,one_pow,zero_pow (by decide : 1 ≠ 0)] at B1
      linear_combination B1
  obtain ⟨hc,hf,hq,hz,hr,hM,hN,hL,he⟩ := main
  refine ⟨hc,hf,hq,hz,hr,hM,hN,hL,?_,he⟩
  rw [hf,hq,hz,hr,hM,hN] at H2
  apply mul_left_injective₀ na
  linear_combination -H2 / 2

end QSR.Integration.Ord.AxisField.Lower
