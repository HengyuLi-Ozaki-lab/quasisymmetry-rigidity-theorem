import Finite86
import Linear87
import Ideal87
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 85000000

theorem centre_principal87 {F : Type} [Field F] [CharZero F]
    {d f z M L U p q r N T V : F}
    (P0 : 2*d^2-7*d+2*f+2*p^2+5/2 = 0)
    (P1 : -16*d^2+6*d*f+41*d/2-9*f+10*p^2+6*p*q+2*z-5 = 0)
    (P2 : 2*M-16*d^3+171*d^2/2-56*d*f+20*d*p^2+8*d*z-66*d+6*f^2+34*f+26*p^2+42*p*q+8*p*r+6*q^2-11*z+25/2 = 0)
    (P3 : 2*L+10*M*d-13*M+10*N*p+195*d^3-104*d^2*f-435*d^2+357*d*f+129*d*p^2+102*d*p*q-86*d*z+240*d-62*f^2+34*f*p^2+20*f*z-134*f+39*p^2+141*p*q+72*p*r+54*q^2+20*q*r+101*z/2-75/2 = 0)
    (P4 : 12*L*d-15*L-122*M*d+30*M*f+70*M+110*N*p+30*N*q+12*T*p+2*U+195*d^4-1695*d^3+1455*d^2*f+186*d^2*p^2-190*d^2*z+4575*d^2/2-270*d*f^2-2120*d*f+348*d*p^2+822*d*p*q+208*d*p*r+156*d*q^2+1275*d*z/2-1965*d/2+450*f^2+264*f*p^2+204*f*p*q-230*f*z+575*f+52*p^2*z+27*p^2+258*p*q+296*p*r+222*q^2+220*q*r+20*r^2+20*z^2-235*z+525/4 = 0)
    (H0 : -15*d*p-2*d*q+2*f*p-3*p-7*q-2*r = 0)
    (H1 : -2*N-14*d^2*p-32*d*p-30*d*q-4*d*r-12*f*p+4*p^3+4*p*z+8*p-3*q-8*r = 0)
    (H2 : 6*M*p-6*N*d-9*N-2*T-110*d^2*p-44*d^2*q-36*d*f*p+171*d*p/2-41*d*q-48*d*r-55*f*p-42*f*q-4*f*r+48*p^3+28*p^2*q-7*p*z-29*p/2+4*q*z+19*q/2-3*r = 0)
    (H3 : 8*L*p+10*M*q-69*N*d-10*N*f-3*N-8*T*d-10*T-2*V-156*d^3*p+447*d^2*p-192*d^2*q-92*d^2*r-468*d*f*p-166*d*f*q+132*d*p^3-36*d*p*z-228*d*p+144*d*q-50*d*r-32*f^2*p+162*f*p-96*f*q-92*f*r+282*p^3+396*p^2*q+52*p^2*r+72*p*q^2-78*p*z+63*p/2-47*q*z-24*q+11*r = 0)
    (G0 : -8*d^3+20*d^2/3-8*d*f+d*p^2+2*d*z+73*d/3+2*f^2-25*f/2+109*p^2/3+29*p*q+2*p*r+2*q^2+11*z/3-125/12 = 0)
    (G1 : 2*M*d+11*M/3+2*N*p+76*d^3/3-32*d^2*f+84*d^2-73*d*f/6+149*d*p^2+33*d*p*q-8*d*z/3-370*d/3-10*f^2-8*f*p^2+6*f*z+148*f/3+56*p^2+156*p*q+131*p*r/3+33*q^2+6*q*r-18*z+125/4 = 0)
    (G2 : 2*L*d+11*L/3+8*M*d/3+8*M*f-47*M/2+175*N*p/3+8*N*q+2*T*p+76*d^4/3+604*d^3/3+299*d^2*f/3+1391*d^2*p^2/6-104*d^2*z/3-2480*d^2/3-74*d*f^2+1169*d*f/3+3109*d*p^2/6+817*d*p*q+268*d*p*r/3+66*d*q^2-373*d*z/6+2355*d/4+17*f^2/6+665*f*p^2/3+10*f*p*q-86*f*z/3-740*f/3+16*p^4-25*p^2*z+23*p^2+655*p*q/2+832*p*r/3+411*q^2/2+365*q*r/3+6*r^2+6*z^2+256*z/3-875/8 = 0)
    (G3 : 8*L*d+10*L*f-29*L-32*M*d^2-410*M*d/3-34*M*f-50*M*p^2+20*M*z+397*M/3+171*N*d*p+1310*N*p/3+196*N*q+20*N*r+73*T*p+10*T*q+2*U*d+11*U/3+2*V*p+352*d^4+201*d^3*f-3810*d^3+4721*d^2*f/3+1896*d^2*p^2+1521*d^2*p*q+82*d^2*z/3+12025*d^2/2+316*d*f^2+975*d*f*p^2-246*d*f*z-23165*d*f/6+406*d*p^2+3373*d*p*q+10763*d*p*r/6+1327*d*q^2+343*d*q*r+2566*d*z/3-23485*d/8-74*f^3+384*f^2+3349*f*p^2/3+1507*f*p*q+105*f*p*r+76*f*q^2-27*f*z/2+5315*f/4+270*p^4+144*p^3*q+764*p^2*z/3-64*p*q*z+469*p*q/2+4321*p*r/6+533*q^2+5225*q*r/6+401*r^2/3-104*z^2/3-460*z+875/2 = 0)
    : 2*p^2=1 ∧ d=(1/2) ∧ f=(1/4-p^2) ∧ z=(p^2+1/8) ∧ M=(p^4-2*p^2+1/16) ∧ L=(-7*p^4+11*p^2/4+1/32) ∧ U=(-p^6+159*p^4/4-69*p^2/16+1/64) ∧ q=(-3*p) ∧ r=(-p^3+7*p) ∧ N=(15*p^3-15*p) ∧ T=(p^5-122*p^3+31*p) ∧ V=(-63*p^5+756*p^3-63*p) := by
  have ef : f=(-d^2+7*d/2-p^2-5/4) := by linear_combination P0/2
  rw [ef] at P1
  have ez : z=(3*d^3-7*d^2+3*d*p^2+37*d/4-19*p^2/2-3*p*q-25/8) := by linear_combination P1/2
  rw [ef] at H0
  have er : r=(-d^2*p-4*d*p-d*q-p^3-11*p/4-7*q/2) := by linear_combination -H0/2
  rw [ef,ez,er] at P2
  have eM : M=(-15*d^4+91*d^3/2-14*d^2*p^2-95*d^2/2+107*d*p^2/2+16*d*p*q+225*d/8+p^4-179*p^2/4-47*p*q/2-3*q^2-55/8) := by linear_combination P2/2
  rw [ef,ez,er] at H1
  have eN : N=(8*d^3*p-3*d^2*p+2*d^2*q+8*d*p^3+3*d*p-4*d*q-7*p^3-6*p^2*q+65*p/4+25*q/2) := by linear_combination -H1/2
  rw [ef,ez,er,eM,eN] at P3
  have eL : L=(105*d^5-392*d^4+90*d^3*p^2+1155*d^3/2-843*d^2*p^2/2-110*d^2*p*q-3195*d^2/8-15*d*p^4+2065*d*p^2/4+485*d*p*q/2+25*d*q^2+1125*d/8+61*p^4/2+10*p^3*q-171*p^2-94*p*q-23*q^2/2-685/32) := by linear_combination P3/2
  rw [ef,ez,er,eM,eN] at H2
  have eT : T=(-71*d^4*p+140*d^3*p-2*d^3*q-70*d^2*p^3-173*d^2*p/2+12*d^2*q+176*d*p^3+70*d*p^2*q+40*d*p+25*d*q/2+p^5-49*p^3/2-24*p^2*q-15*p*q^2-935*p/16-35*q) := by linear_combination -H2/2
  rw [ef,ez,er,eM,eN,eL,eT] at P4
  have eU : U=(-945*d^6+8379*d^5/2-739*d^4*p^2-30723*d^4/4+4091*d^3*p^2+952*d^3*p*q+29785*d^3/4+205*d^2*p^4-14025*d^2*p^2/2-5655*d^2*p*q/2-235*d^2*q^2-63045*d^2/16-1349*d*p^4/2-200*d*p^3*q+34447*d*p^2/8+8703*d*p*q/4+253*d*q^2+17295*d/16-p^6+2041*p^4/4+593*p^3*q/2+45*p^2*q^2-14359*p^2/16-4213*p*q/8-147*q^2/2-7825/64) := by linear_combination P4/2
  rw [ef,ez,er,eM,eN,eL,eT] at H3
  have eV : V=(744*d^5*p-2274*d^4*p-57*d^4*q+720*d^3*p^3+2628*d^3*p+78*d^3*q-2664*d^2*p^3-810*d^2*p^2*q-1539*d^2*p-111*d^2*q/2-24*d*p^5+2064*d*p^3+1270*d*p^2*q+240*d*p*q^2+645*d*p/2-145*d*q/2-6*p^5+15*p^4*q-384*p^3-223*p^2*q/2+18*p*q^2+975*p/8-15*q^3+1615*q/16) := by linear_combination -H3/2
  rw [ef,ez,er] at G0
  have E0 : 8*d^4+2*q^2-8*d*q*p+8*d^2*p^2-17*d^3+11*q*p-21*d*p^2+27/2*d^2+27/2*p^2+3/4*d-25/8 = 0 := by linear_combination G0
  rw [ef,ez,er,eM,eN] at G1
  have E1 : -48*d^5-12*d*q^2+48*d^2*q*p-48*d^3*p^2+155*d^4+q^2-86*d*q*p+180*d^2*p^2+p^4-193*d^3+2*q*p-165*d*p^2+267/2*d^2+p^2-207/4*d+135/16 = 0 := by linear_combination G1
  rw [ef,ez,er,eM,eN,eL,eT] at G2
  have E2 : 384*d^6+96*d^2*q^2-384*d^3*q*p+384*d^4*p^2-1567*d^5-69*d*q^2+1016*d^2*q*p-1778*d^3*p^2+12*q*p^3-19*d*p^4+5247/2*d^4+23/2*q^2-609*d*q*p+2590*d^2*p^2+77/2*p^4-2282*d^3+106*q*p-1333*d*p^2+2235/2*d^2+937/4*p^2-4809/16*d+1125/32 = 0 := by linear_combination G2
  rw [ef,ez,er,eM,eN,eL,eT,eU,eV] at G3
  have E3 : -3840*d^7-960*d^3*q^2+3840*d^4*q*p-3840*d^5*p^2+18649*d^6+1415*d^2*q^2-13204*d^3*q*p+20809*d^4*p^2+57*q^2*p^2-236*d*q*p^3+239*d^2*p^4-p^6-38446*d^5-711*d*q^2+13925*d^2*q*p-39980*d^3*p^2+393*q*p^3-790*d*p^4+174231/4*d^4+493/4*q^2-6049*d*q*p+66757/2*d^2*p^2+2667/4*p^4-58277/2*d^3+3883/4*q*p-25505/2*d*p^2+184395/16*d^2+30025/16*p^2-5025/2*d+15045/64 = 0 := by linear_combination G3
  obtain ⟨hd,hq,hp⟩ := centre_ideal87 E0 E1 E2 E3
  have ed : d=(1: F)/2 := by linear_combination hd/2
  have eq : q= -3*p := by linear_combination hq
  refine ⟨hp,?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · exact ed
  · rw [ef,ed]
    ring
  · rw [ez,ed,eq]
    ring
  · rw [eM,ed,eq]
    ring
  · rw [eL,ed,eq]
    ring
  · rw [eU,ed,eq]
    ring
  · exact eq
  · rw [er,ed,eq]
    ring
  · rw [eN,ed,eq]
    ring
  · rw [eT,ed,eq]
    ring
  · rw [eV,ed,eq]
    ring

end QSR.Integration.Ord.AxisField.Lower
