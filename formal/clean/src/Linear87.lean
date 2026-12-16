import Bits85
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 16000000

/-- Rational form, columns 7-11 multiplied by the residual angular speed. -/
theorem rational87 {F : Type} [Field F] [CharZero F]
    {d f z M L U q r N T V C E : F}
    (P0 : -5*d + 2*f + 5/2*E = 0) 
    (P1 : 3*d - 6*f + 2*z + 6*q - 2*E = 0) 
    (P2 : 73/2*d + 3*f - 7*z + 2*M + 6*q + 8*r + 3/4*E = 0) 
    (P3 : -2089/8*d + 79*f + 5/2*z - 8*M + 2*L - 2*q + 12*r + 10*N + 11/4*E = 0) 
    (P4 : 16833/16*d - 4937/8*f + 579/4*z + 3/2*M - 9*L + 2*U + 23*q + 20*N + 12*T - 105/8*E = 0) 
    (H0 : -9/2*d + f - 8*q - 2*r - 23/4*E = 0) 
    (H1 : 9*d - 6*f + 2*z - 18*q - 10*r - 2*N + 37/4*E = 0) 
    (H2 : -55/4*d + 27/2*f - 19/2*z + 3*M + 5*q - 26*r - 12*N - 2*T - 147/8*E = 0) 
    (H3 : 229/4*d - 21*f + 45/2*z - 15*M + 4*L - 19/2*q + 12*r - 35*N - 14*T - 2*V + 157/8*E = 0) 
    (G0 : 115/4*d - 35/2*f + 14/3*z + 17*q + 2*r + 2*C + 119/24*E = 0) 
    (G1 : 38/3*d + 40*f - 125/6*z + 14/3*M + 27/2*q + 77/3*r + 2*N + 1/2*C + 103/8*E = 0) 
    (G2 : -6329/12*d + 751/12*f + 191/4*z - 145/6*M + 14/3*L + 100/3*q + 35*r + 103/3*N + 2*T - 7/2*C - 1057/16*E = 0) 
    (G3 : 101503/32*d - 31409/24*f + 1399/8*z + 52*M - 55/2*L + 14/3*U - 605/6*q + 103/2*r + 385/6*N + 43*T + 2*V + 37/4*C + 3279/16*E = 0) :
    d=0 ∧ f=0 ∧ z=0 ∧ M=0 ∧ L=0 ∧ U=0 ∧ q=0 ∧ r=0 ∧ N=0 ∧ T=0 ∧ V=0 ∧ C=0 ∧ E=0 := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · linear_combination -893/8*P0 + 9115/24*P1 - 2705/12*P2 - 121/4*P3 - 35*P4 + 31*H0 - 131/2*H1 + 57/2*H2 + 15*H3 - 79/2*G0 + 55/2*G1 + 21*G2 + 15*G3
  · linear_combination 10499/48*P0 - 8695/12*P1 + 30655/72*P2 + 2015/36*P3 + 595/9*P4 - 355/6*H0 + 495/4*H1 - 160/3*H2 - 85/3*H3 + 905/12*G0 - 155/3*G1 - 235/6*G2 - 85/3*G3
  · linear_combination 2534/3*P0 - 45313/16*P1 + 30307/18*P2 + 16255/72*P3 + 4697/18*P4 - 686/3*H0 + 487*H1 - 2551/12*H2 - 671/6*H3 + 884/3*G0 - 2477/12*G1 - 470/3*G2 - 671/6*G3
  · linear_combination -72425/24*P0 + 326385/32*P1 - 108755/18*P2 - 116263/144*P3 - 33761/36*P4 + 2497/3*H0 - 1754*H1 + 18295/24*H2 + 4823/12*H3 - 6365/6*G0 + 17693/24*G1 + 1684/3*G2 + 4823/12*G3
  · linear_combination 991471/128*P0 - 10014527/384*P1 + 986913/64*P2 + 131345/64*P3 + 114905/48*P4 - 34077/16*H0 + 143433/32*H1 - 62141/32*H2 - 16415/16*H3 + 86837/32*G0 - 60075/32*G1 - 22863/16*G2 - 16415/16*G3
  · linear_combination -8806825/768*P0 + 4938173/128*P1 - 26129477/1152*P2 - 861599/288*P3 - 63481/18*P4 + 304793/96*H0 - 423477/64*H1 + 273769/96*H2 + 4535/3*H3 - 770923/192*G0 + 263573/96*G1 + 200921/96*G2 + 4535/3*G3
  · linear_combination -1117/8*P0 + 3809/8*P1 - 3439/12*P2 - 157/4*P3 - 133/3*P4 + 38*H0 - 165/2*H1 + 73/2*H2 + 19*H3 - 99/2*G0 + 71/2*G1 + 27*G2 + 19*G3
  · linear_combination 49507/24*P0 - 20915/3*P1 + 149105/36*P2 + 10003/18*P3 + 5782/9*P4 - 3397/6*H0 + 2401/2*H1 - 1570/3*H2 - 826/3*H3 + 4351/6*G0 - 1520/3*G1 - 1157/3*G2 - 826/3*G3
  · linear_combination -538135/48*P0 + 3630527/96*P1 - 1612667/72*P2 - 430639/144*P3 - 125153/36*P4 + 18497/6*H0 - 26013/4*H1 + 67795/24*H2 + 17879/12*H3 - 47209/12*G0 + 65561/24*G1 + 12479/6*G2 + 17879/12*G3
  · linear_combination 1798163/48*P0 - 6054755/48*P1 + 5361367/72*P2 + 712105/72*P3 + 208187/18*P4 - 61945/6*H0 + 86645/4*H1 - 112477/12*H2 - 29741/6*H3 + 157481/12*G0 - 108617/12*G1 - 41365/6*G2 - 29741/6*G3
  · linear_combination -1417507/96*P0 + 770937/16*P1 - 3838445/144*P2 - 113903/36*P3 - 37828/9*P4 + 50987/12*H0 - 64479/8*H1 + 38707/12*H2 + 10805/6*H3 - 120541/24*G0 + 36185/12*G1 + 27857/12*G2 + 5404/3*G3
  · linear_combination 19895/12*P0 - 67045/12*P1 + 59281/18*P2 + 7861/18*P3 + 4606/9*P4 - 1373/3*H0 + 959*H1 - 1243/3*H2 - 658/3*H3 + 1745/3*G0 - 1199/3*G1 - 914/3*G2 - 658/3*G3
  · linear_combination -2387/6*P0 + 5357/4*P1 - 7123/9*P2 - 1895/18*P3 - 1106/9*P4 + 328/3*H0 - 230*H1 + 299/3*H2 + 158/3*H3 - 418/3*G0 + 289/3*G1 + 220/3*G2 + 158/3*G3

/-- The thirteen original linear equations at the moving centre. -/
theorem centre_kernel87 {F : Type} [Field F] [CharZero F]
    {a w l ν d f z M L U q r N T V C E : F}
    (nv : 2*ν^2=1) (na : a ≠ 0) (nw : w ≠ 0)
    (P0 : (-5)*d + (2)*f + (5*a*w/2)*E = 0) 
    (P1 : (3)*d + (-6)*f + (2)*z + (6*ν)*q + (-2*a*w)*E = 0) 
    (P2 : (73/2)*d + (3)*f + (-7)*z + (2)*M + (6*ν)*q + (8*ν)*r + (3*a*w/4)*E = 0) 
    (P3 : (-2089/8)*d + (79)*f + (5/2)*z + (-8)*M + (2)*L + (-2*ν)*q + (12*ν)*r + (10*ν)*N + (11*a*w/4)*E = 0) 
    (P4 : (16833/16)*d + (-4937/8)*f + (579/4)*z + (3/2)*M + (-9)*L + (2)*U + (23*ν)*q + (20*ν)*N + (12*ν)*T + (-105*a*w/8)*E = 0) 
    (H0 : (-9*ν)*d + (2*ν)*f + (-8)*q + (-2)*r + (-23*a*ν*w/2)*E = 0) 
    (H1 : (18*ν)*d + (-12*ν)*f + (4*ν)*z + (-18)*q + (-10)*r + (-2)*N + (37*a*ν*w/2)*E = 0) 
    (H2 : (-55*ν/2)*d + (27*ν)*f + (-19*ν)*z + (6*ν)*M + (5)*q + (-26)*r + (-12)*N + (-2)*T + (-147*a*ν*w/4)*E = 0) 
    (H3 : (229*ν/2)*d + (-42*ν)*f + (45*ν)*z + (-30*ν)*M + (8*ν)*L + (-19/2)*q + (12)*r + (-35)*N + (-14)*T + (-2)*V + (157*a*ν*w/4)*E = 0) 
    (G0 : (115/4)*d + (-35/2)*f + (14/3)*z + (17*ν)*q + (2*ν)*r + (2)*C + (-2*a*l*ν + 119*a*w/24)*E = 0) 
    (G1 : (38/3)*d + (40)*f + (-125/6)*z + (14/3)*M + (27*ν/2)*q + (77*ν/3)*r + (2*ν)*N + (1/2)*C + (-a*l*ν/2 + 103*a*w/8)*E = 0) 
    (G2 : (-6329/12)*d + (751/12)*f + (191/4)*z + (-145/6)*M + (14/3)*L + (100*ν/3)*q + (35*ν)*r + (103*ν/3)*N + (2*ν)*T + (-7/2)*C + (7*a*l*ν/2 - 1057*a*w/16)*E = 0) 
    (G3 : (101503/32)*d + (-31409/24)*f + (1399/8)*z + (52)*M + (-55/2)*L + (14/3)*U + (-605*ν/6)*q + (103*ν/2)*r + (385*ν/6)*N + (43*ν)*T + (2*ν)*V + (37/4)*C + (-37*a*l*ν/4 + 3279*a*w/16)*E = 0) :
    d=0 ∧ f=0 ∧ z=0 ∧ M=0 ∧ L=0 ∧ U=0 ∧ q=0 ∧ r=0 ∧ N=0 ∧ T=0 ∧ V=0 ∧ C=0 ∧ E=0 := by
  have nz : ν ≠ 0 := by rintro rfl;norm_num at nv
  have t := rational87 (d:=d) (f:=f) (z:=z) (M:=M) (L:=L) (U:=U)
    (q:=ν*q) (r:=ν*r) (N:=ν*N) (T:=ν*T) (V:=ν*V) (C:=C-a*l*ν*E) (E:=a*w*E)
  have z0 : (d)=0 ∧ (f)=0 ∧ (z)=0 ∧ (M)=0 ∧ (L)=0 ∧ (U)=0 ∧ (ν*q)=0 ∧ (ν*r)=0 ∧ (ν*N)=0 ∧ (ν*T)=0 ∧ (ν*V)=0 ∧ (C-a*l*ν*E)=0 ∧ (a*w*E)=0 := by
    apply t
    · linear_combination P0
    · linear_combination P1
    · linear_combination P2
    · linear_combination P3
    · linear_combination P4
    · linear_combination ν*H0 + ((9/2)*d + (-1)*f + (23*a*w/4)*E)*nv
    · linear_combination ν*H1 + ((-9)*d + (6)*f + (-2)*z + (-37*a*w/4)*E)*nv
    · linear_combination ν*H2 + ((55/4)*d + (-27/2)*f + (19/2)*z + (-3)*M + (147*a*w/8)*E)*nv
    · linear_combination ν*H3 + ((-229/4)*d + (21)*f + (-45/2)*z + (15)*M + (-4)*L + (-157*a*w/8)*E)*nv
    · linear_combination G0
    · linear_combination G1
    · linear_combination G2
    · linear_combination G3
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12⟩ := z0
  have he := (mul_eq_zero.mp k12).resolve_left (mul_ne_zero na nw)
  rw [he,mul_zero,sub_zero] at k11
  exact ⟨k0,k1,k2,k3,k4,k5,(mul_eq_zero.mp k6).resolve_left nz,(mul_eq_zero.mp k7).resolve_left nz,(mul_eq_zero.mp k8).resolve_left nz,(mul_eq_zero.mp k9).resolve_left nz,(mul_eq_zero.mp k10).resolve_left nz,k11,he⟩

end QSR.Integration.Ord.AxisField.Lower
