import Block1H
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

namespace Block
noncomputable def rI (p : Block) (c L R S H I : ℂ) : Block :=
  ⟨2*c*p.b+2*p.a+H*S,4*c*p.d+4*p.b+H*(L+R)+I*S,6*c*p.e+6*p.d+I*(L+R),8*p.e,0⟩
noncomputable def rII (p : Block) (c L R H I : ℂ) : Block :=
  ⟨2*c*p.b+c*(3*L+2*R)*H,4*c*p.d+2*p.b+c*(3*L+2*R)*I+2*(L+R)*H,6*c*p.e+4*p.d+2*(L+R)*I,6*p.e,0⟩
noncomputable def rIII (p : Block) (c L H I : ℂ) : Block :=
  ⟨c*p.a+3*c^2*L*H,3*c*p.b+4*p.a+3*c^2*L*I,5*c*p.d+6*p.b,7*c*p.e+8*p.d,10*p.e⟩
noncomputable def rIV (p : Block) (c : ℂ) : Block :=
  ⟨2*c*p.b+4*p.a,4*c*p.d+6*p.b,6*c*p.e+8*p.d,8*c*p.f+10*p.e,12*p.f⟩

variable {E : Type} [_root_.Field E] (ι : ℂ →+* E) (z : E)

theorem pass1 (p : Block) (c L R S H I : ℂ) (u : p.f=0) :
    (2*z*(z+ι c))*p.der ι z+
    (2*z-(0))*(p.ev ι z)-(-(z*(ι H+ι I*z))*(z*ι L+z*ι R+ι S)) =
    z*(p.rI c L R S H I).ev ι z := by
  simp only [ev,der,rI,u,map_mul,map_ofNat,map_pow,map_add,map_zero]
  ring

theorem pass2 (p : Block) (c L R H I : ℂ) (u : p.f=0) :
    z*((2*z*(z+ι c))*p.der ι z)+p.ev ι z*(2*z*(z+ι c))+
    (2*z-(2*ι c+4*z))*(z*p.ev ι z)-(-(z*(ι H+ι I*z))*(z*(3*ι c+2*z)*ι L+2*z*(z+ι c)*ι R)) =
    z^2*(p.rII c L R H I).ev ι z := by
  simp only [ev,der,rII,u,map_mul,map_ofNat,map_pow,map_add,map_zero]
  ring

theorem pass3 (p : Block) (c L H I : ℂ) (u : p.f=0) :
    z^2*((2*z*(z+ι c))*p.der ι z)+p.ev ι z*(2*z*(2*z*(z+ι c)))+
    (2*z-(3*ι c+2*z))*(z^2*p.ev ι z)-(-(z*(ι H+ι I*z))*(3*(ι c)^2*z*ι L)) =
    z^2*(p.rIII c L H I).ev ι z := by
  simp only [ev,der,rIII,u,map_mul,map_ofNat,map_pow,map_add,map_zero]
  ring

theorem pass4 (p : Block) (c : ℂ) :
    z^2*((2*z*(z+ι c))*p.der ι z)+p.ev ι z*(2*z*(2*z*(z+ι c)))+
    (2*z-(4*ι c+2*z))*(z^2*p.ev ι z)-(0) =
    z^3*(p.rIV c).ev ι z := by
  simp only [ev,der,rIV,map_mul,map_ofNat,map_pow,map_add,map_zero]
  ring

noncomputable def result (p : Block) (c L R S H I : ℂ) :=
  (((p.rI c L R S H I).rII c L R H I).rIII c L H I).rIV c

theorem consequences (p : Block) (c L R S H I : ℂ) :
    let Q := p.result c L R S H I
    Q.f=5760*p.e ∧ Q.e=480*(27*c*p.e+L*I+R*I+4*p.d) ∧
    Q.a=12*c^2*(12*c^2*p.e+4*c*L*I+3*c*R*I+24*c*p.d+8*L*H+6*R*H+3*S*I+12*p.b) := by
  dsimp only [result,rI,rII,rIII,rIV]
  exact ⟨by ring,by ring,by ring⟩
end Block

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
