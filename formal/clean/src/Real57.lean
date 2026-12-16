import Four57
import Check57
import Row57
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable (f : Fiber δ (k h) (j h))
variable {O : ValuationSubring K} (place : FastCenter h f O)
    (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h))

theorem measured_g (rows : FieldRows h r) (mf : MeasuredFiber h f)
    {I A B' : ResidueField O}
    (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I)
    (ha : Reduces O (scaledJet h c.e d.w 4 (k h)) A)
    (hb : Reduces O (scaledJet h c.e d.w 4 (j h)) B') :
    rowG57 (residue O c.e) (residue O d.w) (residue O c.V) (residue O d.T)
      (putConstant place.base ((m.b:ℂ)/m.a)) (putConstant place.base ((m.lam:ℂ)/m.a))
      I A B' = 0 := by
  let p : FirstCenter h O :=
    ⟨place.base,place.nonzero,place.curv,place.shear,place.small,place.rate⟩
  have small := fourth_small h r p c d hi ha hb _ g_support
  change Reduces O (((δ (k h))⁻¹)^6*(c.e:K)^4*(d.w:K)^2*
    (read55 h r g57-read55 h r form57)) 0 at small
  rw [g57_vanish h r rows,zero_sub,mul_neg,read_g,norm_g] at small
  obtain ⟨a,u,v,t⟩ := first_rates h p c d
  rw [measured_fast_zero h r f mf place c] at u
  simp only [scaledJet,show 4-1=3 from rfl,show 3/2=1 from rfl,
    show 3-1=2 from rfl,show 2/2=1 from rfl,show 2-1=1 from rfl,
    show 1/2=0 from rfl,pow_one,pow_zero,mul_one] at hi ha hb u v t
  have lift := transport_g place.curv place.shear (place.base.specialize (m.a:ℂ))
    (place.base.specialize (m.b:ℂ)) (place.base.specialize (m.lam:ℂ)) a u hi ha v t hb
    (Reduces.self c.e) (Reduces.self d.w)
  have nz : putConstant place.base (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have out := lift.neg.unique small
  rw [neg_eq_zero,norm_center _ _ _ _ _ _ _ _ _ _ nz] at out
  rw [map_div₀,map_div₀]
  exact (mul_eq_zero.mp out).resolve_left nz

end QSR.Integration.Ord.AxisField.Fast
