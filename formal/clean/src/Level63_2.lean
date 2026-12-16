import Limit63
import Scale63_2
import Assembly62
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16000000
set_option maxRecDepth 9000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} (pc : FirstCenter h O)
  (c : FastChart O (fastU h) (fastV h))

theorem level63_2 {I T A B1 X Y Z W U L : ResidueField O}
    (hi : Reduces O (seed58 h c 3 (k h)) I)
    (ht : Reduces O (seed58 h c 3 (j h)) T)
    (hA : Reduces O (seed58 h c 4 (k h)) A)
    (hB : Reduces O (seed58 h c 4 (j h)) B1)
    (hX : Reduces O (seed58 h c 5 (k h)) X)
    (hY : Reduces O (seed58 h c 5 (j h)) Y)
    (hZ : Reduces O (seed58 h c 6 (k h)) Z)
    (hW : Reduces O (seed58 h c 6 (j h)) W)
    (hU : Reduces O (seed58 h c 7 (k h)) U)
    (hL : Reduces O (seed58 h c 7 (j h)) L) :
    Reduces O (((δ (k h))⁻¹)^11*(c.e:K)^6*read55 h r head63_2)
      (limit63_2 (putConstant pc.base (m.a:ℂ)) (putConstant pc.base (m.b:ℂ)) (putConstant pc.base (m.lam:ℂ)) (residue O c.e) (residue O c.U) (residue O c.V) T I A B1 X Y Z W U) := by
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
  have hk7 : Reduces O (((δ (k h))⁻¹)^7*(c.e:K)^6*δ^[7] (k h)) _ := hU
  have hj7 : Reduces O (((δ (k h))⁻¹)^7*(c.e:K)^6*δ^[7] (j h)) _ := hL
  change Reduces O (((δ (k h))⁻¹)^11*(c.e:K)^6*(((((read55 h r block2_0)+
    (read55 h r block2_1))+
    ((read55 h r block2_2)+
    (read55 h r block2_3)))+
    (((read55 h r block2_4)+
    (read55 h r block2_5))+
    ((read55 h r block2_6)+
    ((read55 h r block2_7)+
    (read55 h r block2_8)))))+
    ((((read55 h r block2_9)+
    (read55 h r block2_10))+
    ((read55 h r block2_11)+
    ((read55 h r block2_12)+
    (read55 h r block2_13))))+
    (((read55 h r block2_14)+
    (read55 h r block2_15))+
    ((read55 h r block2_16)+
    ((read55 h r block2_17)+
    (read55 h r block2_18))))))) _
  simp only [mul_add,read_block2_0,read_block2_1,read_block2_2,read_block2_3,read_block2_4,read_block2_5,read_block2_6,read_block2_7,read_block2_8,read_block2_9,read_block2_10,read_block2_11,read_block2_12,read_block2_13,read_block2_14,read_block2_15,read_block2_16,read_block2_17,read_block2_18]
  exact (((((rate_block2_0 hq hj ha hb hl hk1 hk2 hz).add
    (rate_block2_1 hq hj ha hb hl hk1 hk2 hk3 hz)).add
    ((rate_block2_2 hq hj ha hb hl hk1 hk2 hk3 hz).add
    (rate_block2_3 hq hj ha hb hl hk1 hk2 hk3 hk4 hz))).add
    (((rate_block2_4 hq hj ha hb hl hk1 hk2 hk3 hk4 hk5 hz).add
    (rate_block2_5 hq hj ha hb hl hk1 hk2 hk3 hk5 hk6 hz)).add
    ((rate_block2_6 hq hj ha hb hl hk1 hk2 hk3 hk4 hk6 hj2 hz).add
    ((rate_block2_7 hq hj ha hb hl hk1 hk2 hk5 hk6 hj2 hz).add
    (rate_block2_8 hq hj ha hb hl hk1 hk2 hk3 hk4 hj2 hz))))).add
    ((((rate_block2_9 hq hj ha hb hl hk1 hk2 hk3 hk4 hk5 hj2 hz).add
    (rate_block2_10 hq hj ha hb hl hk1 hk2 hk3 hj2 hj3 hz)).add
    ((rate_block2_11 hq hj ha hb hl hk1 hk2 hk3 hk4 hk5 hj2 hj3 hz).add
    ((rate_block2_12 hq hj ha hb hl hk1 hk2 hk3 hk4 hj2 hj3 hz).add
    (rate_block2_13 hq hj ha hb hl hk1 hk2 hk3 hj2 hj3 hz)))).add
    (((rate_block2_14 hq hj ha hb hl hk1 hk2 hk3 hj2 hj3 hj4 hz).add
    (rate_block2_15 hq hj ha hb hl hk1 hk2 hk3 hk4 hj2 hj4 hz)).add
    ((rate_block2_16 hq hj ha hb hl hk1 hk2 hk3 hj2 hj3 hj4 hz).add
    ((rate_block2_17 hq hj ha hb hl hk1 hk2 hk3 hj2 hj3 hj4 hj5 hz).add
    (rate_block2_18 hq hj ha hb hl hk1 hk2 hj2 hj3 hj5 hj6 hk7 hj7 hz))))))

end QSR.Integration.Ord.AxisField.Fast
