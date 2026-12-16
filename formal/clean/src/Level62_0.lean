import Full62_0
import Assembly60
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16000000
set_option maxRecDepth 9000

noncomputable def limit62_0 {F : Type} [Field F] (ra rb rl rz rk2 rj2 rj3 rk3 rk4 rj4 rk5 : F) : F :=
  (((64000*ra*rz^4+19200*rb*rz^4+11520*rl*rz^4+(-(171008*ra*rk2*rz^3))+(-(88128*rb*rk2*rz^3))+(-(42720*rl*rk2*rz^3))+114944*ra*rk2^2*rz^2+110976*rb*rk2^2*rz^2+45504*rl*rk2^2*rz^2+(-(10208*ra*rk2^3*rz))+(-(37056*rb*rk2^3*rz))+(-(12288*rl*rk2^3*rz))+1152*rb*rk2^4)+
    ((29504*ra*rk3*rz^2+14016*rb*rk3*rz^2+7392*rl*rk3*rz^2+(-(30656*ra*rk2*rk3*rz))+(-(27264*rb*rk2*rk3*rz))+(-(11712*rl*rk2*rk3*rz))+5952*rb*rk2^2*rk3+2016*rl*rk2^2*rk3+1440*ra*rk3^2+768*rb*rk3^2+288*rl*rk3^2+(-(4160*ra*rk4*rz))+(-(2112*rb*rk4*rz)))+
    ((-(1152*rl*rk4*rz))+2720*ra*rk2*rk4+2304*rb*rk2*rk4+1056*rl*rk2*rk4+352*ra*rk5+192*rb*rk5+96*rl*rk5+3616*ra*rj2^2*rz^2)))+
    ((2496*rb*rj2^2*rz^2+1008*rl*rj2^2*rz^2+12816*ra*rk2*rj2^2*rz+4464*rb*rk2*rj2^2*rz+2160*rl*rk2*rj2^2*rz+(-(384*ra*rk2^2*rj2^2))+288*rb*rk2^2*rj2^2+(-(768*ra*rk3*rj2^2))+48*rb*rk3*rj2^2+(-(96*ra*rj2^4)))+
    ((6240*ra*rj2*rj3*rz+2016*rb*rj2*rj3*rz+936*rl*rj2*rj3*rz+1152*ra*rk2*rj2*rj3+1152*rb*rk2*rj2*rj3+504*rl*rk2*rj2*rj3+240*ra*rj3^2+144*rb*rj3^2+72*rl*rj3^2+808*ra*rj2*rj4)+
    (192*rb*rj2*rj4+96*rl*rj2*rj4))))

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} (pc : FirstCenter h O)
  (c : FastChart O (fastU h) (fastV h))

theorem level62_0 {I T A B1 X Y : ResidueField O}
    (hi : Reduces O (seed58 h c 3 (k h)) I)
    (ht : Reduces O (seed58 h c 3 (j h)) T)
    (hA : Reduces O (seed58 h c 4 (k h)) A)
    (hB : Reduces O (seed58 h c 4 (j h)) B1)
    (hX : Reduces O (seed58 h c 5 (k h)) X)
    (hY : Reduces O (seed58 h c 5 (j h)) Y) :
    Reduces O (((δ (k h))⁻¹)^9*(c.e:K)^4*read55 h r head60_0)
      (limit62_0 (putConstant pc.base (m.a:ℂ)) (putConstant pc.base (m.b:ℂ)) (putConstant pc.base (m.lam:ℂ)) (residue O c.e) (residue O c.U) (residue O c.V) T I A B1 X) := by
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
  change Reduces O (((δ (k h))⁻¹)^9*(c.e:K)^4*(((read55 h r block0_0)+
    ((read55 h r block0_1)+
    (read55 h r block0_2)))+
    ((read55 h r block0_3)+
    ((read55 h r block0_4)+
    (read55 h r block0_5))))) _
  simp only [mul_add,read_block0_0,read_block0_1,read_block0_2,read_block0_3,read_block0_4,read_block0_5]
  exact (((full_block0_0 hq hj ha hb hl hk1 hk2 hz).add
    ((full_block0_1 hq hj ha hb hl hk1 hk2 hk3 hk4 hz).add
    (full_block0_2 hq hj ha hb hl hk1 hk2 hk3 hk4 hk5 hj2 hz))).add
    ((full_block0_3 hq hj ha hb hl hk1 hk2 hk3 hj2 hj3 hz).add
    ((full_block0_4 hq hj ha hb hl hk1 hk2 hk3 hj2 hj3 hj4 hz).add
    (full_block0_5 hq hj ha hb hl hk1 hj2 hj4 hj5))))

end QSR.Integration.Ord.AxisField.Fast
