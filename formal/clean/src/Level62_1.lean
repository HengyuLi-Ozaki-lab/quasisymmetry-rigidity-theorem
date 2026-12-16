import Full62_1
import Assembly60
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16000000
set_option maxRecDepth 9000

noncomputable def limit62_1 {F : Type} [Field F] (ra rb rl rz rk2 rj2 rj3 rk3 rk4 rj4 rk5 rj5 rk6 : F) : F :=
  (((((-(576000*ra*rz^5))+(-(96000*rb*rz^5))+(-(80640*rl*rz^5))+1944064*ra*rk2*rz^4+525312*rb*rk2*rz^4+360000*rl*rk2*rz^4+(-(2001664*ra*rk2^2*rz^3))+(-(949824*rb*rk2^2*rz^3))+(-(526560*rl*rk2^2*rz^3))+635968*ra*rk2^3*rz^2+628992*rb*rk2^3*rz^2+276672*rl*rk2^3*rz^2+(-(30624*ra*rk2^4*rz)))+
    ((-(112320*rb*rk2^4*rz))+(-(36864*rl*rk2^4*rz))+1152*rb*rk2^5+(-(377536*ra*rk3*rz^3))+(-(130176*rb*rk3*rz^3))+(-(79680*rl*rk3*rz^3))+590848*ra*rk2*rk3*rz^2+360576*rb*rk2*rk3*rz^2+182208*rl*rk2*rk3*rz^2+(-(153248*ra*rk2^2*rk3*rz))+(-(226176*rb*rk2^2*rk3*rz))+(-(89760*rl*rk2^2*rk3*rz))+16512*rb*rk2^3*rk3))+
    ((4032*rl*rk2^3*rk3+(-(37856*ra*rk3^2*rz))+(-(28032*rb*rk3^2*rz))+(-(12576*rl*rk3^2*rz))+4320*ra*rk2*rk3^2+14208*rb*rk2*rk3^2+4896*rl*rk2*rk3^2+54464*ra*rk4*rz^2+18240*rb*rk4*rz^2+12000*rl*rk4*rz^2+(-(65056*ra*rk2*rk4*rz))+(-(40128*rb*rk2*rk4*rz))+(-(20640*rl*rk2*rk4*rz))+8160*ra*rk2^2*rk4)+
    ((12864*rb*rk2^2*rk4+5184*rl*rk2^2*rk4+5600*ra*rk3*rk4+3840*rb*rk3*rk4+1632*rl*rk3*rk4+(-(5920*ra*rk5*rz))+(-(2304*rb*rk5*rz))+(-(1440*rl*rk5*rz))+4128*ra*rk2*rk5+3072*rb*rk2*rk5+1440*rl*rk2*rk5+352*ra*rk6+192*rb*rk6)+
    (96*rl*rk6+(-(15648*ra*rj2^2*rz^3))+2784*rb*rj2^2*rz^3+(-(1152*rl*rj2^2*rz^3))+50656*ra*rk2*rj2^2*rz^2))))+
    (((56544*rb*rk2*rj2^2*rz^2+20976*rl*rk2*rj2^2*rz^2+59152*ra*rk2^2*rj2^2*rz+13488*rb*rk2^2*rj2^2*rz+5856*rl*rk2^2*rj2^2*rz+(-(1296*ra*rk2^3*rj2^2))+576*rb*rk2^3*rj2^2+10832*ra*rk3*rj2^2*rz+2784*rb*rk3*rj2^2*rz+1200*rl*rk3*rj2^2*rz+(-(2136*ra*rk2*rk3*rj2^2))+1824*rb*rk2*rk3*rj2^2+432*rl*rk2*rk3*rj2^2)+
    (((-(312*ra*rk4*rj2^2))+336*rb*rk4*rj2^2+144*rl*rk4*rj2^2+2424*ra*rj2^4*rz+648*rb*rj2^4*rz+360*rl*rj2^4*rz+(-(324*ra*rk2*rj2^4))+72*rb*rk2*rj2^4)+
    (12096*ra*rj2*rj3*rz^2+15552*rb*rj2*rj3*rz^2+4896*rl*rj2*rj3*rz^2+63264*ra*rk2*rj2*rj3*rz+27216*rb*rk2*rj2*rj3*rz+11736*rl*rk2*rj2*rj3*rz+2808*ra*rk2^2*rj2*rj3+3168*rb*rk2^2*rj2*rj3+1008*rl*rk2^2*rj2*rj3+24*ra*rk3*rj2*rj3)))+
    ((1296*rb*rk3*rj2*rj3+504*rl*rk3*rj2*rj3+492*ra*rj2^3*rj3+216*rb*rj2^3*rj3+108*rl*rj2^3*rj3+6480*ra*rj3^2*rz+2736*rb*rj3^2*rz+1152*rl*rj3^2*rz+1872*ra*rk2*rj3^2+1584*rb*rk2*rj3^2+720*rl*rk2*rj3^2)+
    ((9168*ra*rj2*rj4*rz+3648*rb*rj2*rj4*rz+1536*rl*rj2*rj4*rz+5272*ra*rk2*rj2*rj4+2112*rb*rk2*rj2*rj4+960*rl*rk2*rj2*rj4+1288*ra*rj3*rj4+480*rb*rj3*rj4+240*rl*rj3*rj4)+
    (1064*ra*rj2*rj5+240*rb*rj2*rj5+120*rl*rj2*rj5)))))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} (pc : FirstCenter h O)
  (c : FastChart O (fastU h) (fastV h))

theorem level62_1 {I T A B1 X Y Z W : ResidueField O}
    (hi : Reduces O (seed58 h c 3 (k h)) I)
    (ht : Reduces O (seed58 h c 3 (j h)) T)
    (hA : Reduces O (seed58 h c 4 (k h)) A)
    (hB : Reduces O (seed58 h c 4 (j h)) B1)
    (hX : Reduces O (seed58 h c 5 (k h)) X)
    (hY : Reduces O (seed58 h c 5 (j h)) Y)
    (hZ : Reduces O (seed58 h c 6 (k h)) Z)
    (hW : Reduces O (seed58 h c 6 (j h)) W) :
    Reduces O (((δ (k h))⁻¹)^10*(c.e:K)^5*read55 h r head60_1)
      (limit62_1 (putConstant pc.base (m.a:ℂ)) (putConstant pc.base (m.b:ℂ)) (putConstant pc.base (m.lam:ℂ)) (residue O c.e) (residue O c.U) (residue O c.V) T I A B1 X Y Z) := by
  have hq := pc.curv
  have hj := pc.shear
  have ha : Reduces O (realInclusion m.a) _ := pc.base.specialize (m.a:ℂ)
  have hb : Reduces O (realInclusion m.b) _ := pc.base.specialize (m.b:ℂ)
  have hl : Reduces O (realInclusion m.lam) _ := pc.base.specialize (m.lam:ℂ)
  have hz := Reduces.self c.e
  have hk1 : Reduces O ((δ (k h))⁻¹ * δ (k h)) 1 := by
    rw [inv_mul_cancel₀ pc.nonzero]; exact Reduces.one O
  have hk2 : Reduces O (((δ (k h))⁻¹)^2*(c.e:K)*δ^[2] (k h)) (residue O c.U) := by
    refine ⟨c.U,?_,rfl⟩
    rw [c.first,mul_comm ((δ (k h))⁻¹ ^ 2),mul_assoc]
    rfl
  have hj2 : Reduces O (((δ (k h))⁻¹)^2*(c.e:K)*δ^[2] (j h)) (residue O c.V) := by
    refine ⟨c.V,?_,rfl⟩
    rw [c.second,mul_comm ((δ (k h))⁻¹ ^ 2),mul_assoc]
    rfl
  have hk3 : Reduces O (((δ (k h))⁻¹)^3*(c.e:K)^2*δ^[3] (k h)) _ := hi
  have hj3 : Reduces O (((δ (k h))⁻¹)^3*(c.e:K)^2*δ^[3] (j h)) _ := ht
  have hk4 : Reduces O (((δ (k h))⁻¹)^4*(c.e:K)^3*δ^[4] (k h)) _ := hA
  have hj4 : Reduces O (((δ (k h))⁻¹)^4*(c.e:K)^3*δ^[4] (j h)) _ := hB
  have hk5 : Reduces O (((δ (k h))⁻¹)^5*(c.e:K)^4*δ^[5] (k h)) _ := hX
  have hj5 : Reduces O (((δ (k h))⁻¹)^5*(c.e:K)^4*δ^[5] (j h)) _ := hY
  have hk6 : Reduces O (((δ (k h))⁻¹)^6*(c.e:K)^5*δ^[6] (k h)) _ := hZ
  have hj6 : Reduces O (((δ (k h))⁻¹)^6*(c.e:K)^5*δ^[6] (j h)) _ := hW
  change Reduces O (((δ (k h))⁻¹)^10*(c.e:K)^5*((((read55 h r block1_0)+
    (read55 h r block1_1))+
    ((read55 h r block1_2)+
    ((read55 h r block1_3)+
    (read55 h r block1_4))))+
    (((read55 h r block1_5)+
    ((read55 h r block1_6)+
    (read55 h r block1_7)))+
    ((read55 h r block1_8)+
    ((read55 h r block1_9)+
    (read55 h r block1_10)))))) _
  simp only [mul_add,read_block1_0,read_block1_1,read_block1_2,read_block1_3,read_block1_4,read_block1_5,read_block1_6,read_block1_7,read_block1_8,read_block1_9,read_block1_10]
  exact ((((full_block1_0 hq hj ha hb hl hk1 hk2 hz).add
    (full_block1_1 hq hj ha hb hl hk1 hk2 hk3 hz)).add
    ((full_block1_2 hq hj ha hb hl hk1 hk2 hk3 hk4 hz).add
    ((full_block1_3 hq hj ha hb hl hk1 hk2 hk3 hk4 hk5 hk6 hz).add
    (full_block1_4 hq hj ha hb hl hk1 hk2 hk3 hk4 hk5 hk6 hj2 hz)))).add
    (((full_block1_5 hq hj ha hb hl hk1 hk2 hk3 hj2 hz).add
    ((full_block1_6 hq hj ha hb hl hk1 hk2 hk3 hk4 hj2 hj3 hz).add
    (full_block1_7 hq hj ha hb hl hk1 hk2 hk3 hk4 hj2 hj3 hz))).add
    ((full_block1_8 hq hj ha hb hl hk1 hk2 hk3 hj2 hj3 hz).add
    ((full_block1_9 hq hj ha hb hl hk1 hk2 hk3 hj2 hj3 hj4 hj5 hz).add
    (full_block1_10 hq hj ha hb hl hk1 hk2 hj2 hj5 hj6)))))

end QSR.Integration.Ord.AxisField.Fast
