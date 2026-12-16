import JointCases145
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


noncomputable def shiftListW4b (ρ : K) (lit : List ℤ) (x : K) : K :=
  lit.foldl (fun (y : K) (j : ℤ) => ρ*δ y-(j:K)*y) x

noncomputable def weightW4b (n : ℤ) (lit : List ℤ) : ℤ :=
  (lit.map (fun j => n-j)).prod

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ s t x : K}
    {d : ResidueField O} {i j : ℤ}

noncomputable def ModeW4b (O : ValuationSubring K) (ρ : K) (i : ℤ) (s : K) : Prop :=
  Reduces O (ρ*δ s/s) (i:ResidueField O) ∧ s ≠ 0

theorem ModeW4b.mul (a : ModeW4b O ρ i s) (b : ModeW4b O ρ j t) :
    ModeW4b O ρ (i+j) (s*t) := by
  refine ⟨?_,mul_ne_zero a.2 b.2⟩
  rw [Int.cast_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  convert a.1.add b.1 using 1
  field_simp [a.2,b.2]
  ring

theorem ModeW4b.inv (a : ModeW4b O ρ i s) : ModeW4b O ρ (-i) (1/s) := by
  rw [one_div]
  refine ⟨?_,inv_ne_zero a.2⟩
  rw [Int.cast_neg,Derivation.leibniz_inv,smul_eq_mul]
  convert a.1.neg using 1
  field_simp [a.2]
  ring

theorem ModeW4b.pow (a : ModeW4b O ρ i s) (n : ℕ) :
    ModeW4b O ρ ((n:ℤ)*i) (s^n) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul,ModeW4b,show δ 1 = 0 by simpa using derivative_numeral δ 1,mul_zero,
      div_one,Int.cast_zero]
    exact ⟨Reduces.zero _,one_ne_zero⟩
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul a

theorem filterW4b (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d) (mr : ρ ∈ intrinsic h)
    (mₛ : s ∈ intrinsic h) (mode : ModeW4b O ρ i s)
    (mx : x ∈ intrinsic h) (ox : x ∈ O) (dx : Reduces O (ρ*δ x) 0)
    (lit : List ℤ) :
    Tiny134 O s (shiftListW4b ρ lit (s*x)-(weightW4b i lit:K)*(s*x)) := by
  have first : Tiny134 O s (ρ*δ (s*x)-(i:K)*(s*x)) := by
    unfold Tiny134
    have c := (mode.1.sub (coef136 co i)).mul (Reduces.self (⟨_,ox⟩ : O))
    rw [sub_self,zero_mul] at c
    convert c.add dx using 1
    · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      change _ = (ρ*δ s/s-(i:K))*x+ρ*δ x
      field_simp [mode.2]
      ring
    · rw [zero_add]
  have go (l : List ℤ) (b : ℤ) (y : K) (my : y ∈ intrinsic h)
      (e : Tiny134 O s (y-(b:K)*(s*x))) :
      Tiny134 O s (shiftListW4b ρ l y - (weightW4b i l:K)*b*(s*x)) := by
    induction l generalizing b y with
    | nil =>
      simpa only [shiftListW4b,List.foldl_nil,weightW4b,List.map_nil,List.prod_nil,
        Int.cast_one,one_mul] using e
    | cons j l ih =>
      have ed := e.rate tan nd scale
        (sub_mem my (mul_mem (intCast_mem (intrinsic h) b) (mul_mem mₛ mx)))
      rw [map_sub,Derivation.leibniz,Derivation.map_intCast,smul_zero,
        add_zero,smul_eq_mul] at ed
      have next : Tiny134 O s ((ρ*δ y-(j:K)*y)-(((i-j)*b:ℤ):K)*(s*x)) := by
        convert (ed.sub (e.num j)).add (first.num b) using 1
        push_cast
        ring
      have cur := ih ((i-j)*b) _ (sub_mem (mul_mem mr (intrinsic_stable h _ my))
        (mul_mem (intCast_mem (intrinsic h) j) my)) next
      unfold shiftListW4b weightW4b at *
      rw [List.foldl_cons,List.map_cons,List.prod_cons]
      convert cur using 1
      push_cast
      ring
  have base : Tiny134 O s (s*x-((1:ℤ):K)*(s*x)) := by
    rw [Int.cast_one,one_mul,sub_self]
    exact Tiny134.zero140 _ _
  simpa only [Int.cast_one,mul_one] using go lit 1 _ (mul_mem mₛ mx) base

end QSR.Integration.Ord.AxisField.Lower
