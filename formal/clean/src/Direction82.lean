import Cost82
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
 {η : K}

/-- Select a common divisor in the original field. Padding slots are zero. -/
private theorem normalize82 {F : Type} [Field F] {R : ValuationSubring F}
    {t₀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ : F}
    (ne : t₇ ≠ 0) (h₀ : Reduces R t₀ 0) (h₁ : Reduces R t₁ 0)
    (h₂ : Reduces R t₂ 0) (h₃ : Reduces R t₃ 0) (h₄ : Reduces R t₄ 0)
    (h₅ : Reduces R t₅ 0) (h₆ : Reduces R t₆ 0) (h₇ : Reduces R t₇ 0) :
    ∃ (σ : F) (a b c d e f g l : ResidueField R), σ ≠ 0 ∧ Reduces R σ 0 ∧
      Reduces R (t₀/σ) a ∧ Reduces R (t₁/σ) b ∧ Reduces R (t₂/σ) c ∧
      Reduces R (t₃/σ) d ∧ Reduces R (t₄/σ) e ∧ Reduces R (t₅/σ) f ∧
      Reduces R (t₆/σ) g ∧ Reduces R (t₇/σ) l ∧
      ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0 ∧ l=0) := by
  let v : Fin 10 → F := ![t₀,t₁,t₂,t₃,t₄,t₅,t₆,0,0,t₇]
  have small : ∀ i, Reduces R (v i) 0 := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact h₆
    · exact Reduces.zero R
    · exact Reduces.zero R
    · exact h₇
  obtain ⟨σ,y,nz,red,u,i,hi⟩ := direction66 (x:=v) ne small
  refine ⟨σ,_,_,_,_,_,_,_,_,nz,red,u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 9,?_⟩
  rintro ⟨a,b,c,d,e,f,g,l⟩
  have pad {i} (z : v i = 0) : y i = 0 := by
    have p := u i
    rw [z,zero_div] at p
    exact p.unique (Reduces.zero R)
  have all : y i = 0 := by
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
    · exact f
    · exact g
    · exact pad rfl
    · exact pad rfl
    · exact l
  exact zero_ne_one (all.symm.trans hi)

noncomputable def Delta82 := (hor81 h 1)^2+(ver81 h 1)^2

private theorem slots82_direction {σ : K} {d₂ q₂ d₃ q₃ d₄ q₄ : ResidueField O}
    (slots : ∀ i : ℕ, i<36 → (k h)⁻¹^wt77 i * η^speed77 i * symbol55 h r i ∈ O)
    (co : ConstantsIn O)
    (h₂ : Reduces O (η^2*hor81 h 2/σ) d₂) (v₂ : Reduces O (η^2*ver81 h 2/σ) q₂)
    (h₃ : Reduces O (η^3*hor81 h 3/σ) d₃) (v₃ : Reduces O (η^3*ver81 h 3/σ) q₃)
    (h₄ : Reduces O (η^4*hor81 h 4/σ) d₄) (v₄ : Reduces O (η^4*ver81 h 4/σ) q₄) :
    ∀ i : ℕ, i<36 → (k h)⁻¹^wt77 i * η^speed77 i * symbol55 h r i / σ^higher82 i ∈ O := by
  letI : CharZero (ResidueField O) := co.characteristic
  have ra : Reduces O (realInclusion m.a) (putConstant co (m.a:ℂ)) := co.specialize _
  have na : putConstant co (m.a:ℂ) ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have hor (n : ℕ) {z : ResidueField O} (hz : Reduces O (η^n*hor81 h n/σ) z) :
      (k h)⁻¹^3 * η^n * δ^[n+1] (k h) / σ ∈ O := by
    have p := as_member (hz.div (two.mul ra) (mul_ne_zero (by norm_num) na))
    have nz := (two.mul ra).nonzero (mul_ne_zero (by norm_num) na)
    have eq : η^n*hor81 h n/σ = (2*realInclusion m.a)*((k h)⁻¹^3 * η^n * δ^[n+1] (k h) / σ) := by
      unfold hor81
      ring
    rwa [eq,mul_div_cancel_left₀ _ nz] at p
  have ver (n : ℕ) {z : ResidueField O} (hz : Reduces O (η^n*ver81 h n/σ) z) :
      (k h)⁻¹^0 * η^n * δ^[n+1] (j h) / σ ∈ O := by
    have p := as_member (hz.div ra na)
    have eq : η^n*ver81 h n/σ = realInclusion m.a*((k h)⁻¹^0 * η^n * δ^[n+1] (j h) / σ) := by
      unfold ver81
      ring
    rwa [eq,mul_div_cancel_left₀ _ (ra.nonzero na)] at p
  intro i hi
  by_cases q : (19 ≤ i ∧ i ≤ 21) ∨ (25 ≤ i ∧ i ≤ 27)
  · rw [higher82,if_pos q,pow_one]
    rcases q with ⟨lo,up⟩|⟨lo,up⟩
    · interval_cases i
      · exact hor 2 h₂
      · exact hor 3 h₃
      · exact hor 4 h₄
    · interval_cases i
      · exact ver 2 v₂
      · exact ver 3 v₃
      · exact ver 4 v₄
  rw [higher82,if_neg q,pow_zero,div_one]
  exact slots i hi

theorem direction82 {x p : ResidueField O}
    (g : Tangent69 h O η) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (slots : ∀ i : ℕ, i<36 → (k h)⁻¹^wt77 i * η^speed77 i * symbol55 h r i ∈ O)
    (co : ConstantsIn O) (h₁ : Reduces O (η*hor81 h 1) x)
    (v₁ : Reduces O (η*ver81 h 1) p) (null : x^2+p^2=0)
    (h₂ : Reduces O (η^2*hor81 h 2) 0) (v₂ : Reduces O (η^2*ver81 h 2) 0)
    (h₃ : Reduces O (η^3*hor81 h 3) 0) (v₃ : Reduces O (η^3*ver81 h 3) 0)
    (h₄ : Reduces O (η^4*hor81 h 4) 0) (v₄ : Reduces O (η^4*ver81 h 4) 0) :
    ∃ (σ : K) (C d₂ q₂ d₃ q₃ d₄ q₄ E : ResidueField O), σ ≠ 0 ∧ Reduces O σ 0 ∧
      Reduces O (η^2*Delta82 h/σ) C ∧
      Reduces O (η^2*hor81 h 2/σ) d₂ ∧ Reduces O (η^2*ver81 h 2/σ) q₂ ∧
      Reduces O (η^3*hor81 h 3/σ) d₃ ∧ Reduces O (η^3*ver81 h 3/σ) q₃ ∧
      Reduces O (η^4*hor81 h 4/σ) d₄ ∧ Reduces O (η^4*ver81 h 4/σ) q₄ ∧
      Reduces O (η/(k h)⁻¹^2/σ) (putConstant co (m.a:ℂ)*E) ∧
      (∀ i : ℕ, i<36 → (k h)⁻¹^wt77 i * η^speed77 i * symbol55 h r i / σ^higher82 i ∈ O) ∧
      ¬(C=0 ∧ d₂=0 ∧ q₂=0 ∧ d₃=0 ∧ q₃=0 ∧ d₄=0 ∧ q₄=0 ∧ E=0) := by
  have z := (h₁.pow 2).add (v₁.pow 2)
  rw [null,mul_pow,mul_pow,← mul_add] at z
  have nz : η/(k h)⁻¹^2 ≠ 0 :=
    div_ne_zero g.ne (pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h))))
  obtain ⟨σ,C,d₂,q₂,d₃,q₃,d₄,q₄,e,nσ,rσ,c,a,b,d,f,l,t,u,ne⟩ :=
    normalize82 nz z h₂ v₂ h₃ v₃ h₄ v₄ sm
  have na : putConstant co (m.a:ℂ) ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  refine ⟨σ,C,d₂,q₂,d₃,q₃,d₄,q₄,e/putConstant co (m.a:ℂ),nσ,rσ,c,a,b,d,f,l,t,?_,
    slots82_direction h r slots co a b d f l t,?_⟩
  · rw [mul_div_cancel₀ _ na]
    exact u
  rintro ⟨A,B,C,D,E,F,G,H⟩
  exact ne ⟨A,B,C,D,E,F,G,(div_eq_zero_iff.mp H).resolve_right na⟩

end QSR.Integration.Ord.AxisField.Lower

