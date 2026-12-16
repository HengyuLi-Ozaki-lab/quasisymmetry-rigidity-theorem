import JointCases145
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 40000000
set_option maxRecDepth 74000

theorem cubicNorm0h {F : Type} [Field F] [CharZero F]
    (a l k S r p x w M : F) (nk : k ≠ 0) (ns : S ≠ 0)
    (ha : a=S*k^2) (hl : l=r*S) (hp : p*S^2-k^2=0)
    (eq : let U := S^2*(x+(13*r-74)/28+(r/2-1))
          let L := (27*a*l*k^2-102*a^2)/(28*k^4)
          let B := a*l/(2*k^2)-a^2/k^4
          let G := a^2/k^4
          let C := (l^2-k^2)*5/128
          (U-L)*((U-B)^2+G*(S*w)^2+2*G*C)=S^6*M) :
    x*((x+(13*r-74)/28)^2+w^2+5*(r^2-p)/64)=M := by
  have eL : (27*a*l*k^2-102*a^2)/(28*k^4)=S^2*((13*r-74)/28+(r/2-1)) := by
    rw [ha,hl];field_simp [nk];ring
  have eB : a*l/(2*k^2)-a^2/k^4=S^2*(r/2-1) := by
    rw [ha,hl];field_simp [nk];ring
  have eG : a^2/k^4=S^2 := by rw [ha];field_simp [nk];ring
  have eC : (l^2-k^2)*5/128=S^2*(5*(r^2-p)/128) := by rw [hl,←sub_eq_zero.mp hp];ring
  dsimp only at eq
  rw [eL,eB,eG,eC] at eq
  apply mul_left_cancel₀ (pow_ne_zero 6 ns)
  linear_combination eq

theorem shearNorm0h {F : Type} [Field F] [CharZero F]
    (a b l k S r q T w V : F) (nk : k ≠ 0)
    (ha : a=S*k^2) (hl : l=r*S) (hq : q*S^2-a*b=0)
    (eq : V + a*b + (S*w)^2 = a*l/k^2-a^2/k^4-2*(S^2*(T+(r/2-1)))) :
    V=S^2*(1-q-2*T-w^2) := by
  have e : a*l/k^2-a^2/k^4=S^2*(r-1) := by
    rw [ha,hl];field_simp [nk];ring
  rw [e] at eq
  linear_combination eq+hq

theorem freeAffine0h (X U : K) (S C : ℂ) (tr : Transcendental ℂ U)
    (eq : U = algebraMap ℂ K S*(X+algebraMap ℂ K C)) : Transcendental ℂ X := by
  intro alg
  haveI := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have e := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {X})
  have mx := IntermediateField.mem_adjoin_simple_self ℂ X
  rw [e] at mx
  obtain ⟨z,ez⟩ := IntermediateField.mem_bot.mp mx
  rw [eq,←ez,←map_add,←map_mul] at tr
  exact tr (isAlgebraic_algebraMap _)

end QSR.Integration.Ord.AxisField.Lower
