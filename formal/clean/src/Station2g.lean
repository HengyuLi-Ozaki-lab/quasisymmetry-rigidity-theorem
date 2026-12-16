import Flow2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 65000

noncomputable def gateU2g {F : Type} [Field F] (p : F) := 2*p^4-p^3-10*p^2+28*p-16
noncomputable def gateV2g {F : Type} [Field F] (p : F) := 8*p^4+2*p^3+8*p^2-56*p+32

theorem gate2g {F : Type} [Field F] [CharZero F] {p m e : F}
    (hq : -e*p+2*e+8*m*p-8*m+8*p^2=0) (b : eqB2g p m e 0=0) :
    gateU2g p*m+gateV2g p=0 ∧ gateU2g p≠0 := by
  have k : gateU2g p*m+gateV2g p=0 := by
    unfold gateU2g gateV2g
    unfold eqB2g at b
    apply (mul_right_injective₀ (by norm_num : (8:F) ≠ 0))
    linear_combination (2-p)*b - (-m*p^2+4*m-p^3-4*p^2+16*p-32)*hq
  refine ⟨k,?_⟩
  intro n
  rw [n,zero_mul,zero_add] at k
  unfold gateU2g at n
  unfold gateV2g at k
  have r : 12*p^2*((p-1)*(p+1))=0 := by linear_combination k+2*n
  rcases mul_eq_zero.mp r with l|l
  · have r0 := (mul_eq_zero.mp l).resolve_left (by norm_num)
    have u : p=0 := Classical.byContradiction fun np => pow_ne_zero 2 np r0
    rw [u] at n
    norm_num at n
  rcases mul_eq_zero.mp l with h|h
  · rw [sub_eq_zero.mp h] at n
    norm_num at n
  · rw [eq_neg_of_add_eq_zero_left h] at n
    norm_num at n

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {p c d e q Q M : ResidueField O}

theorem num2g (co : ConstantsIn O) (n : ℕ) : Pair74 h O η 1 (n:ResidueField O) 0 := by
  simpa only [map_natCast] using (Pair74.cst (h:=h) (η:=η) co (n:ℂ))

theorem gate_rate2g (co : ConstantsIn O) (g : Tangent69 h O η)
    (dp : Pair74 h O η 1 p 0) (dm : Pair74 h O η 1 d M)
    (de : Pair74 h O η 1 e (e*(2-d)))
    (np : p≠2) (hq : -e*p+2*e+8*d*p-8*d+8*p^2=0) (b : eqB2g p d e 0=0) :
    M=0 ∧ e*(2-d)=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨k,n⟩ := gate2g hq b
  have num := num2g (h:=h) (η:=η) co
  have p2 := dp.fixed dp
  have p3 := p2.fixed dp
  have p4 := p2.fixed p2
  have u : Pair74 h O η 1 (gateU2g p) 0 := by
    have t := (((((num 2).fixed p4).add (negPair74 p3)).add (negPair74 ((num 10).fixed p2))).add
      ((num 28).fixed dp)).add (negPair74 (num 16))
    simp only [Nat.cast_ofNat] at t
    unfold gateU2g
    convert t using 1 <;> ring
  have v : Pair74 h O η 1 (gateV2g p) 0 := by
    have t := (((((num 8).fixed p4).add ((num 2).fixed p3)).add ((num 8).fixed p2)).add
      (negPair74 ((num 56).fixed dp))).add (num 32)
    simp only [Nat.cast_ofNat] at t
    unfold gateV2g
    convert t using 1 <;> ring
  have r := ((u.times dm).add v).zero g k
  rw [mul_zero,add_zero,add_zero] at r
  have m0 := (mul_eq_zero.mp r).resolve_left n
  refine ⟨m0,?_⟩
  rw [m0] at dm
  have t := ((((negPair74 (de.times dp)).add ((num 2).times de)).add
    (((num 8).fixed dm).fixed dp)).add (negPair74 ((num 8).fixed dm))).add ((num 8).fixed p2)
  simp only [Nat.cast_ofNat] at t
  have eq := t.zero g (by linear_combination hq)
  exact (mul_eq_zero.mp (show (2-p)*(e*(2-d))=0 by linear_combination eq)).resolve_left
    (sub_ne_zero.mpr (Ne.symm np))

theorem station2g {F : Type} [Field F] [CharZero F] {p m e : F}
    (md : eqM2g p m e 0=0)
    (ed : e*(2-m)=0)
    (hq : -e*p+2*e+8*m*p-8*m+8*p^2=0) (b : eqB2g p m e 0=0) :
    (p=0 ∨ p= -1) ∧ m=2 ∧ e=8 := by
  unfold eqM2g at md
  unfold eqB2g at b
  have em : e≠0 := by
    intro e0
    subst e
    have z : m*(m+p-2)=0 := by linear_combination md/4
    rcases mul_eq_zero.mp z with m0|m0
    · subst m
      have r : (512:F)=0 := by
        linear_combination (-5*p^3+6*p^2+118*p+188)*hq + (5*p+4)*b
      norm_num at r
    · have r : m=2-p := by linear_combination m0
      rw [r] at b hq
      have o : (896:F)=0 := by
        linear_combination (54*p^3-207*p^2-408*p-1028)*hq - 81*b
      norm_num at o
  have m2 := (sub_eq_zero.mp ((mul_eq_zero.mp ed).resolve_left em)).symm
  subst m
  have e8 : e=8 := by
    by_cases hp : p=0
    · rw [hp] at hq
      linear_combination hq/2
    have s : p*(e-8)=0 := by linear_combination -md
    exact sub_eq_zero.mp ((mul_eq_zero.mp s).resolve_left hp)
  subst e
  have z : p*(p+1)=0 := by linear_combination hq/8
  exact ⟨(mul_eq_zero.mp z).imp_right eq_neg_of_add_eq_zero_left,rfl,rfl⟩

theorem fixed_null2g (co : ConstantsIn O) (g : Tangent69 h O η)
    (dp : Pair74 h O η 1 p q) (dq : Pair74 h O η 1 q Q)
    (dm : Pair74 h O η 1 d M) (de : Pair74 h O η 1 e (e*(2-d)))
    (np : p≠2) (md : eqM2g p d e M=0) (hq : eqQ2g p d e q Q=0) (b : eqB2g p d e q=0)
    (z : q=0) :
    (p= -2 ∧ e=4*d ∧ M=(2-d)*d) ∨ ((p=0 ∨ p= -1) ∧ d=2 ∧ e=8) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have q0 := dq.zero g z
  subst q Q
  by_cases eq : p= -2
  · left
    subst p
    unfold eqB2g at b
    unfold eqM2g at md
    have e4 : e=4*d := by linear_combination -b/72
    exact ⟨rfl,e4,by linear_combination md/4-e4/2⟩
  have z := sub_ne_zero.mpr eq
  rw [sub_neg_eq_add] at z
  unfold eqQ2g at hq
  have r : -e*p+2*e+8*d*p-8*d+8*p^2=0 :=
    (mul_eq_zero.mp (show (p+2)*(-e*p+2*e+8*d*p-8*d+8*p^2)=0 by
      linear_combination hq)).resolve_left z
  obtain ⟨m0,e0⟩ := gate_rate2g co g dp dm de np r b
  subst M
  exact .inr (station2g md e0 r b)

end QSR.Integration.Ord.AxisField.Lower
