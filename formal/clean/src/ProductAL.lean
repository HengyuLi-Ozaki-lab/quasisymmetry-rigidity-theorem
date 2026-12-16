import SecondAL
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TestAL
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [_root_.Field F]

noncomputable def comb (x y z r T W L J H η : F) :=
  let E := 4*z+4*z^2*r
  8*E*pC x y z E + η*qC x y z E T W L J H
theorem product0 (x y z r T W L J H : F) :
    8*(4*z+4*z^2*r)*pC x y z (4*z+4*z^2*r) =
      (x-px z r)*facX x y z r T W L J H+(y-py z r)*facY x y z r T W L J H+r^3*facC x y z r T W L J H := by
  unfold pC px py facX facY facC
  ring

theorem product1 [CharZero F] (x y z r T W L J H : F) (nz : z≠0) :
    2*z^2*(qC x y z (4*z+4*z^2*r) T W L J H +
        ax z T W L J*facX x y z r T W L J H+ay z T W L J*facY x y z r T W L J H) =
      x*quaX x y z r T W L J H+y*quaY x y z r T W L J H+r*quaR x y z r T W L J H := by
  have ax0 : 2*z^2*ax z T W L J=(((4*T)+(((-1)*(T*(z^2)))+((-48)*(L*(z^2)))))+((((-30)*(z*W))+((-4)*(J*(z^2))))+((3*(z*T))+(13*(W*(z^2)))))) := by
    unfold ax
    field_simp
    <;> ring
  have ay0 : 2*z^2*ay z T W L J=(((8*T)+(((-96)*(L*(z^2)))+((-60)*(z*W))))+((((-8)*(J*(z^2)))+((-6)*(T*(z^2))))+((2*(z*T))+(26*(W*(z^2)))))) := by
    unfold ay
    field_simp
    <;> ring
  rw [mul_add,mul_add,←mul_assoc _ (ax _ _ _ _ _),←mul_assoc _ (ay _ _ _ _ _),ax0,ay0]
  unfold qC facX facY quaX quaY quaR
  ring

theorem projected [CharZero F] (n t w l j i D : F) (nz : n≠0) :
  2*n^2*((a₁ n t w l j i*D)*((((-18432)*(n^2))+(((-2048)*(n^3))+(18432*n))))+(u₁ n t w l j i*D)*((((-9216)*n)+((1024*(n^3))+(4608*(n^2)))))+(c₁ n t*D)*((((-442368)*(n^4))+(((-276480)*(n^5))+((-12288)*(n^6))))))+
    D*((-6*n)*(((((((-835584)*(l*(n^3)))+((-522240)*(w*(n^2))))+(((-192512)*(w*(n^3)))+((-81920)*(l*(n^4)))))+((((-73728)*(i*(n^3)))+((-69632)*(j*(n^3))))+(((-54784)*(t*(n^3)))+(((-25600)*(t*(n^4)))+((-8192)*(j*(n^4)))))))+(((((-3072)*(j*(n^5)))+((-2048)*(t*(n^5))))+((1024*(i*(n^5)))+((4096*(l*(n^6)))+(20992*(w*(n^5))))))+(((24576*(l*(n^5)))+(26624*(i*(n^4))))+((69632*(n*t))+((91648*(t*(n^2)))+(161792*(w*(n^4)))))))))+(-12*n)*(((((((-47616)*(w*(n^4)))+((-40192)*(t*(n^2))))+(((-34816)*(n*t))+((-28672)*(l*(n^5)))))+((((-4096)*(i*(n^4)))+((-2304)*(w*(n^5))))+(((-2048)*(l*(n^6)))+(((-512)*(i*(n^5)))+((-512)*(j*(n^5)))))))+((((3072*(t*(n^4)))+(4096*(j*(n^4))))+((9216*(t*(n^3)))+(18432*(i*(n^3)))))+(((34816*(j*(n^3)))+(36352*(w*(n^3))))+((59392*(l*(n^4)))+((261120*(w*(n^2)))+(417792*(l*(n^3)))))))))+((((((-344064)*(t*(n^4)))+((-282624)*(t*(n^3))))+(((-88064)*(w*(n^6)))+(((-53248)*(t*(n^5)))+(2560*(t*(n^6))))))+(((16384*(j*(n^6)))+((36864*(j*(n^5)))+(156672*(w*(n^5)))))+((196608*(l*(n^6)))+((442368*(l*(n^5)))+(552960*(w*(n^4))))))))) = 768*n^5*t*D := by
  unfold a₁ u₁ c₁
  field_simp
  <;> ring

end QSR.Integration.Ord.AxisField.Lower.TestAL
