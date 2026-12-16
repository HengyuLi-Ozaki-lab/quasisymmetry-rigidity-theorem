import JointCases145
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 130000000
set_option maxRecDepth 74000


noncomputable def term0h {F : Type} [Field F] (r p q c : F) : F :=
  -(-4*c + 69*p*r - 138*p + 4*q*r^2 - 160*q*r + 304*q - 21*r^3 + 106*r^2 - 128*r)/4
theorem normalize0h {F : Type} [Field F] [CharZero F]
    (a b l k i o j S r p q t w v z c : F) (nk : k ≠ 0) (ns : S ≠ 0)
    (ha : a=S*k^2) (hl : l=r*S) (hz : o=0)
    (hq : q*S^2-a*b=0) (hp : p*S^2-k^2=0)
    (hr : 8*(-a*b*l*k^2+4*a*k^2*(i+1)-2*b*k^2*j)+5*a*k^2-21*a*l^2=0)
    (row :
      let U := S^2*(t+(r/2-1))
      let W := S*w
      let V := S^3*v
      let Z := S^4*z
      8*k^12*(-(W^2*U^2)+5*W*U*V+2*U*Z+2*V^2)+
      ((((((16))*(a^2))*(k^8))+(((((8))*a)*l)*(k^10)))*W^2*U + (((((((((-((4)))*(a^2))*(k^10))+((((16))*(a^4))*(k^4)))+((((-((16)))*l)*(a^3))*(k^6)))+((((-((4)))*i)*(a^2))*(k^10)))+(((((28))*b)*(a^3))*(k^8)))+(((b*l)*(a^2))*(k^10)))+((((((2))*a)*b)*j)*(k^10)))*W^2 +
       ((((-((12)))*a)*o)*(k^10))*W*U + (((((16))*(a^2))*(k^8))+((((-((20)))*a)*l)*(k^10)))*W*V + ((((((-((6)))*b)*o)*(a^2))*(k^10))+((((((6))*l)*o)*(a^2))*(k^8)))*W + ((-((24)))*(k^12))*U^3 +
       ((((((24))*(a^2))*(k^8))+(((((4))*a)*b)*(k^12)))+(((((28))*a)*l)*(k^10)))*U^2 + ((((((((((-((16)))*(a^2))*(k^10))+((((48))*(a^4))*(k^4)))+((((-((40)))*l)*(a^3))*(k^6)))+((((-((8)))*(a^2))*(k^8))*(l^2)))+(((((16))*i)*(a^2))*(k^10)))+(((((80))*b)*(a^3))*(k^8)))+(((((-((8)))*a)*b)*j)*(k^10)))+(((((-((8)))*b)*l)*(a^2))*(k^10)))*U + (((((16))*(a^2))*(k^8))+((((-((8)))*a)*l)*(k^10)))*Z + k^12*S^6*c)=0) :
    16*t*z+16*v^2+(40*t-24)*w*v+(-8*t^2+32*t+(5*p+224*q-5*r^2-64*r-64)/8)*w^2+
      (-24*t^3+4*(q-2*r+24)*t^2+(-(69*p-144*q-25*r^2+144)/2)*t+term0h r p q c)=0 := by
  subst a l o
  dsimp only at row
  unfold term0h
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 12 nk) (pow_ne_zero 6 ns))
  rw [mul_zero]
  linear_combination row - (S^3*k^10*(2*r + 4*t - w^2 - 4)/8)*hr - (S^4*k^12*(r^2 - 40*r - 4*t^2 - 72*t - 28*w^2 + 76))*hq -
    (S^4*k^12*(138*r + 276*t - 5*w^2 - 276)/8)*hp

end QSR.Integration.Ord.AxisField.Lower
