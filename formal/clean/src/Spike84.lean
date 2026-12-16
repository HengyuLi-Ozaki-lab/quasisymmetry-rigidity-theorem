import Radial83
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

theorem spike84 {F : Type} [Field F] {R : ValuationSubring F}
    (a b c d : F) (bad : ¬(a∈R ∧ b∈R ∧ c∈R ∧ d∈R)) :
    ∃ γ : F, Reduces R γ 0 ∧ γ*a∈R ∧ γ*b∈R ∧ γ*c∈R ∧ γ*d∈R ∧
      ¬ (Reduces R (γ*a) 0 ∧ Reduces R (γ*b) 0 ∧ Reduces R (γ*c) 0 ∧ Reduces R (γ*d) 0) := by
  let x : Fin 10 → F := ![a,b,c,d,a,b,c,d,a,1]
  obtain ⟨i,ni,good⟩ := largest66 R x one_ne_zero Finset.univ
  let γ := (x i)⁻¹
  have eq : γ*x i = 1 := inv_mul_cancel₀ ni
  have m (j) : γ*x j ∈ R := by
    rw [mul_comm,← div_eq_mul_inv]
    exact good j (Finset.mem_univ j)
  have pole : x i ∉ R := by
    intro mem
    apply bad
    have p (j) : x j ∈ R := by
      have t := R.toSubring.mul_mem mem (m j)
      rwa [← mul_assoc,mul_comm (x i),eq,one_mul] at t
    exact ⟨p 0,p 1,p 2,p 3⟩
  obtain ⟨q,n,_,s⟩ := pole_inverse pole
  have red : Reduces R γ 0 := ⟨q,eq_inv_of_mul_eq_one_left n,s⟩
  refine ⟨γ,red,m 0,m 1,m 2,m 3,?_⟩
  rintro ⟨A,B,C,D⟩
  have miss : Reduces R (γ*x i) 0 := by
    fin_cases i
    · exact A
    · exact B
    · exact C
    · exact D
    · exact A
    · exact B
    · exact C
    · exact D
    · exact A
    · change Reduces R (γ*1) 0
      rwa [mul_one]
  rw [eq] at miss
  exact zero_ne_one (miss.unique (Reduces.one R))

end QSR.Integration.Ord.AxisField.Lower
