import Expose0ah
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 840000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}
open EndW0r Time0s Time0t
variable {z : K} {a b l p q rk κ ξ J d v C D T : ResidueField O}

variable {n : ℕ}
theorem Strip.access (g : Strip h O e i z n ι ξ T J d v C D) (r : Remaining)
    (tz : Reduces O z 0) (van : n≠0 → m.lam=0 ∧ r.p₂ 1=0) :
    Pull O (k h) e z n (mask (shifted h r i)) (values g r) := by
  let ρ := values g r
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nz : basis ρ≠0 :=
    mul_ne_zero one_ne_zero ((map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  have m0 := g.lift r van
  have fr : Frame O (k h) e z (kp n) ep zp (mask (shifted h r i)) := by
    refine ⟨g.co,g.hk,g.te,tz,nk,g.ne,g.nz,basis_ne h r,?_,?_⟩
    · rw [show kp n 0= -1 by simp only [kp,bias];split <;> rfl,
        show kp n 2=0 by simp only [kp,bias];split <;> rfl]
      change (k h^((-1:ℤ)+0)*e^((0:ℤ)+0)*z^((0:ℤ)+0)*(k h*realInclusion m.a))⁻¹∈O
      rw [add_zero,add_zero,zpow_neg_one,zpow_zero,zpow_zero,mul_one,mul_one,
        inv_mul_cancel_left₀ nk]
      simpa only [map_inv₀] using g.co ((m.a:ℂ)⁻¹)
    intro j hj
    obtain ⟨u,hu,_⟩ := m0 j hj
    exact as_member hu
  exact ⟨⟨fr,nz,⟨_,g.bk,Correct.atom ρ 10⟩,m0⟩,⟨_,g.rz0,Correct.atom ρ 11⟩⟩

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
