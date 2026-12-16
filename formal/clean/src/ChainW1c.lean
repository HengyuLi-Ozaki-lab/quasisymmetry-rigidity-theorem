import SlopeW1b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

theorem finite_chainW1c {O : ValuationSubring K} {ε k j q D F M : K}
    {y z t u d f m : ResidueField O} (co : ConstantsIn O)
    (unit : ε*δ k=1) (dj : δ j=q*δ k)
    (dq : δ q=D*δ k) (dd : δ D=F*δ k) (df : δ F=M*δ k)
    (rq : Reduces O (k^3*q) u) (rd : Reduces O (k^4*D) d)
    (rf : Reduces O (k^5*F) f) (rm : Reduces O (k^6*M) m)
    (ry : Reduces O (ε^2*(k*δ^[2] k)) y) (rz : Reduces O (ε^3*(k^2*δ^[3] k)) z)
    (rt : Reduces O (ε^4*(k^3*δ^[4] k)) t) :
    Reduces O (ε*(k^3*δ j)) u ∧ Reduces O (ε^2*(k^4*δ^[2] j)) (u*y+d) ∧
    Reduces O (ε^3*(k^5*δ^[3] j)) (u*z+3*d*y+f) ∧
    Reduces O (ε^4*(k^6*δ^[4] j)) (u*t+4*d*z+3*d*y^2+6*f*y+m) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : CharZero (ResidueField O) := co.characteristic
  have a : δ (δ j)=q*δ (δ k)+D*δ k^2 := by
    rw [dj,Derivation.leibniz,dq,smul_eq_mul,smul_eq_mul]
    ring
  have b : δ (δ (δ j))=q*δ (δ (δ k))+3*D*δ k*δ (δ k)+F*δ k^3 := by
    rw [a,map_add,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz_pow,dq,dd]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 by decide]
    ring
  have c : δ (δ (δ (δ j)))=q*δ (δ (δ (δ k)))+4*D*δ k*δ (δ (δ k))+
      3*D*δ (δ k)^2+6*F*δ k^2*δ (δ k)+M*δ k^4 := by
    rw [b]
    simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,dq,dd,df,derivative_numeral δ 3,
      smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 3-1=2 by decide]
    ring
  have n3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have n4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have n6 : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have rX : Reduces O (ε*δ k) 1 := by rw [unit]; exact Reduces.one O
  change Reduces O (ε^2*(k*δ (δ k))) y at ry
  change Reduces O (ε^3*(k^2*δ (δ (δ k)))) z at rz
  change Reduces O (ε^4*(k^3*δ (δ (δ (δ k))))) t at rt
  refine ⟨?_,?_,?_,?_⟩
  · rw [dj]
    convert rq.mul rX using 1 <;> ring
  · change Reduces O (ε^2*(k^4*δ (δ j))) _
    rw [a]
    convert (rq.mul ry).add (rd.mul (rX.pow 2)) using 1 <;> ring
  · change Reduces O (ε^3*(k^5*δ (δ (δ j)))) _
    rw [b]
    convert ((rq.mul rz).add (((n3.mul rd).mul rX).mul ry)).add (rf.mul (rX.pow 3)) using 1 <;> ring
  · change Reduces O (ε^4*(k^6*δ (δ (δ (δ j))))) _
    rw [c]
    convert ((((rq.mul rt).add (((n4.mul rd).mul rX).mul rz)).add
      ((n3.mul rd).mul (ry.pow 2))).add (((n6.mul rf).mul (rX.pow 2)).mul ry)).add
      (rm.mul (rX.pow 4)) using 1 <;> ring

def FaceW1c {F : Type} [Field F] (u d f m y z : F) : Prop :=
  (4+u^2)*(y^2+z)+(5*d*u+8*u^2-28)*y+d^2+6*d*u+f*u+2*u^2+20=0 ∧
  3*(d+3*u)*(2*y^2+z)+(36*d+7*f+24*u)*y+6*d+7*f+m-6*u=0 ∧
  3*(d+3*u)*(4+u^2)*y^2+((4+u^2)*(36*d+7*f+24*u)-3*(d+3*u)*(5*d*u+8*u^2-28))*y+
    (4+u^2)*(6*d+7*f+m-6*u)-3*(d+3*u)*(d^2+6*d*u+f*u+2*u^2+20)=0

theorem finishW1c {F : Type} [Field F] {y z t u d f m : F}
    (p : 2*u^2*y+2*u^2+6*u*(u*y+d)+u*(u*z+3*d*y+f)+(u*y+d)^2+4*y^2-28*y+4*z+20=0)
    (h : (u*t+4*d*z+3*d*y^2+6*f*y+m)-t*u+3*u*y^2+18*u*y+2*u*z-6*u+
      15*(u*y+d)*y-(u*y+d)*z+6*(u*y+d)+(u*z+3*d*y+f)*y+7*(u*z+3*d*y+f)=0) :
    FaceW1c u d f m y z := by
  refine ⟨?_,?_,?_⟩
  · linear_combination p
  · linear_combination h
  · linear_combination (4+u^2)*h - 3*(d+3*u)*p

end QSR.Integration.Ord.AxisField.Lower
