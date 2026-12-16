import ApplyGf
import Proof0aa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGf
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}


variable {r : Remaining} {ρ E ξ : ℂ}
open Spectrum0x

theorem last_branch (rows : FieldRows h r) (ends : EndsW0j h) (td : Spectrum0x.Tangent h r)
    (co : ConstantsIn O) (out : k h∉O) (ix : X h∈O) (nt : torque h∉O)
    {S : ValuationSubring K} (cs : ConstantsIn S) (s : StrongEnd h S) :
    ∃ w x t, Seven h r O w x t ∧ Chosen m r ∧
      short h O (X h-c x) ∧ short h O (torque h/k h-c t) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have pr := (physical_end r rows ends cs s.1 s.2.1 s.2.2).2.1.1
  have lab := Strong0aa.strong rows ends cs s
  obtain ⟨w,x,t,v,nx,nz,a⟩ := FastGe.residual rows td co out ix nt pr lab
  rcases a with ⟨rel,e,f⟩|⟨rel,e,f⟩
  · obtain ⟨p,rp,eq⟩ := Spectrum0x.scaled v.base v.rx v.rt (.inr (.inr (.inr rel)))
    have q : x=putConstant co (2/3)*w := by
      rw [map_div₀,map_ofNat,map_ofNat]
      linear_combination rel/3
    have c : (ShearGd.datum m r:ℂ)= -46 := by exact_mod_cast f
    have te : t^2=putConstant co (-1) := by rw [e,map_neg,map_one]
    obtain ⟨w,x,t,b⟩ := extract v nz nx pr lab rp eq (by norm_num) q te c
    exact (two_stop b rows).elim
  · obtain ⟨p,rp,eq⟩ := Spectrum0x.scaled v.base v.rx v.rt (.inr (.inr (.inl rel)))
    have q : x=putConstant co (7/16)*w := by
      rw [map_div₀,map_ofNat,map_ofNat]
      linear_combination rel/16
    have c : (ShearGd.datum m r:ℂ)= -175/16 := by exact_mod_cast f
    have te : t^2=putConstant co (1/32) := by rw [e,map_div₀,map_one,map_ofNat]
    obtain ⟨w,x,t,b⟩ := extract v nz nx pr lab rp eq (by norm_num) q te c
    exact ⟨w,x,t,b,seven_lock b rows⟩

end QSR.Integration.Ord.AxisField.Lower.FastGf
