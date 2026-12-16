import Steps1H
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1

structure Block where
  a : ℂ
  b : ℂ
  d : ℂ
  e : ℂ
  f : ℂ

namespace Block

section
variable {E : Type} [_root_.Field E]
noncomputable def ev (p : Block) (ι : ℂ →+* E) (z : E) :=
  ι p.a+ι p.b*z+ι p.d*z^2+ι p.e*z^3+ι p.f*z^4
noncomputable def der (p : Block) (ι : ℂ →+* E) (z : E) :=
  ι p.b+2*ι p.d*z+3*ι p.e*z^2+4*ι p.f*z^3
end

variable {η : K} {z q : ResidueField O}

theorem differential (co : ConstantsIn O) (p : Block) (d : Pair74 h O η 1 z q) :
    Pair74 h O η 1 (p.ev (putConstant co) z) (q*p.der (putConstant co) z) := by
  let c := Pair74.cst (h:=h) (η:=η) co
  have b := ((c p.a).add ((c p.b).times d)).add ((c p.d).times (square d))
  have v := (b.add ((c p.e).times ((square d).times d))).add ((c p.f).times (square (square d)))
  unfold ev der
  convert v using 1 <;> ring

open Polynomial in
theorem topThree (co : ConstantsIn O) {w : ResidueField O} (p : Block)
    (tr : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
          Transcendental ℂ w)
    (y : (w^2)^3*p.ev (putConstant co) (w^2)=0) :
    p.f=0 ∧ p.e=0 ∧ p.a=0 := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  let P : Polynomial ℂ := C p.a*Polynomial.X^6+C p.b*Polynomial.X^8+C p.d*Polynomial.X^10+
    C p.e*Polynomial.X^12+C p.f*Polynomial.X^14
  have k : P=0 := by
    apply SmallAB.inj tr
    simp only [P,map_mul,map_add,map_pow,aeval_X,aeval_C,map_zero]
    change putConstant co p.a*w^6+putConstant co p.b*w^8+putConstant co p.d*w^10+
      putConstant co p.e*w^12+putConstant co p.f*w^14=0
    unfold ev at y
    linear_combination y
  refine ⟨?_,?_,?_⟩
  · simpa [P,coeff_add,coeff_C_mul_X_pow] using congrArg (fun f => Polynomial.coeff f 14) k
  · simpa [P,coeff_add,coeff_C_mul_X_pow] using congrArg (fun f => Polynomial.coeff f 12) k
  · simpa [P,coeff_add,coeff_C_mul_X_pow] using congrArg (fun f => Polynomial.coeff f 6) k
end Block

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
