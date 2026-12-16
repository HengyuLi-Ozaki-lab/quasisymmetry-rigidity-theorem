import Assembly113
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000


def Cone118 (O : ValuationSubring K) (E T G : K) : Prop :=
  ∃ (σ : K) (t g l : ResidueField O),
    (σ=T ∨ σ=G) ∧ σ ≠ 0 ∧ Reduces O σ 0 ∧ Reduces O (T/σ) t ∧ Reduces O (G/σ) g ∧
    (t=1 ∨ g=1) ∧ Reduces O (E/σ) 0 ∧
    Reduces O ((G*T*(G+2*T)/E)/σ) (-11*g-32*t) ∧
    Reduces O (E/σ^2) l ∧ g*t*(g+2*t)+l*(11*g+32*t)=0 ∧
    (l=0 → g=0 ∨ t=0 ∨ g+2*t=0)

theorem only118 {O : ValuationSubring K} {E T G : K} (co : ConstantsIn O)
    (cone : Cone112 O E T G)
    (ban : ∀ (t : ResidueField O), G ≠ 0 → Reduces O (T/G) t → Reduces O (E/G) 0 →
      Reduces O (G^2/E) 0 → False) : Cone118 O E T G := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨σ,t,g,choice,ns,ts,st,sg,unit,se,sq,charts⟩ := cone
  rcases charts with ⟨l,rl,eq,lim⟩ | ⟨tiny,lin⟩
  · exact ⟨σ,t,g,l,choice,ns,ts,st,sg,unit,se,sq,rl,eq,lim⟩
  have ng : g ≠ 0 := by
    intro zero
    rcases unit with one|one
    · rw [zero,one] at lin
      norm_num at lin
    · exact one_ne_zero (one.symm.trans zero)
  have nz := (div_ne_zero_iff.mp (sg.nonzero ng)).1
  have inv := sg.inv ng
  rw [inv_div] at inv
  have tG := st.mul inv
  have eG := se.mul inv
  rw [div_mul_div_cancel₀ ns] at tG
  rw [div_mul_div_cancel₀ ns,zero_mul] at eG
  have gE := (sg.pow 2).mul tiny
  rw [div_pow,div_mul_div_cancel₀ (pow_ne_zero 2 ns),mul_zero] at gE
  exact (ban _ nz tG eG gE).elim

end QSR.Integration.Ord.AxisField.Lower

