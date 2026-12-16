import Data105
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

theorem dp105 {ρ E T V U G F L C σ : K} {d z g : ResidueField O}
    (tan : Tangent69 h O η) (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (co : ConstantsIn O) (s : Seed105 O ρ E T V G σ z g)
    (mem : (V+2*T+U+G)/E ∈ intrinsic h)
    (nc : Reduces O C 1) (p : Reduces O ((V+2*T+U+G)/E) 0)
    (dt : ρ*δ T=U-T^2-(V-1)*T) (dv : ρ*δ V=F-(1+2*(V-1))*V)
    (du : ρ*δ U=L-(T+2*(V-1))*U) (dg : ρ*δ G=(-(V-1+T)+E*C)*G) :
    Reduces O (((F-(1+2*(V-1))*V) + 2*(U-T^2-(V-1)*T) +
      (L-(T+2*(V-1))*U) - (V-1+T)*G)/E) 0 := by
  have pair : Pair74 h O η 1 0 (d*0) := by
    simpa only [map_zero,mul_zero] using (Pair74.cst (h:=h) (η:=η) co 0)
  have dp := transport102 h tan nd scale s.ne s.rate s.rv mem p pair
  have aux := dp.sub (nc.mul s.rg)
  rw [map_add,map_add,map_add,show δ (2*T)=2*δ T by
    rw [show (2:K)=1+1 by norm_num,add_mul,one_mul,map_add,add_mul,one_mul],
    mul_add ρ,mul_add ρ,mul_add ρ,mul_left_comm ρ 2,dt,dv,du,dg] at aux
  have ne := s.ne
  convert aux using 1
  · field_simp [ne]
    ring
  · ring

end QSR.Integration.Ord.AxisField.Lower

