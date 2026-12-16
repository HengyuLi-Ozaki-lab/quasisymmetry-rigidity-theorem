import Finite123
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000


def Cone123 (O : ValuationSubring K) (E T G : K) : Prop :=
  Cone118 O E T G ∧
  ((∃ (σ : K) (t g : ResidueField O),
    (σ=T ∨ σ=G) ∧ σ ≠ 0 ∧ Reduces O σ 0 ∧ Reduces O (T/σ) t ∧ Reduces O (G/σ) g ∧
    (t=1 ∨ g=1) ∧ Reduces O (E/σ) 0 ∧ Reduces O (E/σ^2) 0 ∧
    (g=0 ∨ t=0 ∨ g+2*t=0)) ∨
   (∃ (t μ : ResidueField O), G ≠ 0 ∧ μ ≠ 0 ∧ Reduces O (T/G) t ∧ Reduces O (E/G) 0 ∧
    Reduces O (G^2/E) μ ∧ 11+32*t+μ*t*(1+2*t)=0 ∧
    6+μ*(45+268*t+316*t^2)+μ^2*(7*t+24*t^2+20*t^3)=0 ∧
    16*t^2+263*t+88=0 ∧ μ=(377-16*t)/632 ∧
    170+416*t+μ*(277+2556*t+6220*t^2+4672*t^3)+
      μ^2*(63*t+316*t^2+532*t^3+304*t^4) ≠ 0))

theorem cone123 {O : ValuationSubring K} {E T G : K} (co : ConstantsIn O)
    (cone : Cone118 O E T G)
    (steps : ∀ (t μ : ResidueField O), G ≠ 0 → Reduces O (T/G) t → Reduces O (E/G) 0 →
      Reduces O (G^2/E) μ → 11+32*t+μ*t*(1+2*t)=0 ∧ 6+μ*(45+268*t+316*t^2)+μ^2*(7*t+24*t^2+20*t^3)=0) :
    Cone123 O E T G := by
  letI : CharZero (ResidueField O) := co.characteristic
  refine ⟨cone,?_⟩
  obtain ⟨σ,t,g,l,choice,ns,ts,st,sg,unit,se,_,rl,eq,lim⟩ := cone
  by_cases nl : l=0
  · exact .inl ⟨σ,t,g,choice,ns,ts,st,sg,unit,se,nl ▸ rl,lim nl⟩
  have ng : g ≠ 0 := by
    intro zero
    rcases unit with one|one
    · rw [zero,one] at eq
      norm_num at eq
      exact nl eq
    · exact one_ne_zero (one.symm.trans zero)
  have nz := (div_ne_zero_iff.mp (sg.nonzero ng)).1
  have inv := sg.inv ng
  rw [inv_div] at inv
  have tG := st.mul inv
  have eG := se.mul inv
  rw [div_mul_div_cancel₀ ns] at tG
  rw [div_mul_div_cancel₀ ns,zero_mul] at eG
  have gE := (sg.pow 2).mul (rl.inv nl)
  rw [div_pow,inv_div,div_mul_div_cancel₀ (pow_ne_zero 2 ns)] at gE
  obtain ⟨cub,quart⟩ := steps _ _ nz tG eG gE
  exact .inr ⟨_,_,nz,mul_ne_zero (pow_ne_zero 2 ng) (inv_ne_zero nl),tG,eG,gE,cub,quart,
    finite123 _ _ cub quart⟩

end QSR.Integration.Ord.AxisField.Lower

