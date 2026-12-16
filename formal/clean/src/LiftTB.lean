import JetTB
import DataTB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTB
open FaceZ




variable {η γ ρ : K} {R D Y Q : ResidueField O} {i : ℂ}

theorem Hyp.datum (p : Hyp h O η R i γ ρ D Y Q) (r : Remaining) :
    Data O (η*k h) ρ (k h)⁻¹ (η*tilt h i) (turn i)
      (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam)
      (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 2))
      (η*W h) (η*X h) (η^2*δ (X h)) (η^3*δ (δ (X h))) (η^4*δ (δ (δ (X h))))
      (η*torque h) (η^2*δ (torque h)) (η^3*δ (δ (torque h)))
      (η^4*δ (δ (δ (torque h)))) ((η*k h)^2) η (η*(k h)⁻¹^2)
      R D Y Q (putConstant p.g.co i) (putConstant p.g.co (m.a:ℂ))
      (putConstant p.g.co (m.b:ℂ)) (putConstant p.g.co (m.lam:ℂ))
      (putConstant p.g.co (r.p₂ 0:ℂ)) (putConstant p.g.co (r.p₂ 2:ℂ)) := by
  have g := p.g
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  letI : CharZero (ResidueField O) := g.co.characteristic
  have ri : Reduces O (turn i) (putConstant g.co i) := g.co.specialize i
  have two : Reduces O 2 2 := by simpa only [Nat.cast_ofNat] using EqualAD.numV O 2
  have six : Reduces O 6 6 := by simpa only [Nat.cast_ofNat] using EqualAD.numV O 6
  have s3 := g.st.pow 3
  rw [zero_pow (by decide : 3≠0)] at s3
  have ra := g.co.specialize (m.a:ℂ)
  have rl := g.co.specialize (m.lam:ℂ)
  obtain ⟨rx,rd,re,rg⟩ := CommonTA.dx g
  obtain ⟨rf,rj,ro⟩ := p.jets
  have z2 : (η*k h)*((k h)⁻¹)^3=η*(k h)⁻¹^2 := by field_simp;ring
  have z1 : (η*k h)*(k h)⁻¹=η := by field_simp
  refine ⟨root (algebraMap ℂ K) p.hi,root (putConstant g.co) p.hi,.ofBase ra,
    .ofBase (g.co.specialize (m.b:ℂ)),.ofBase rl,
    .ofBase (g.co.specialize (r.p₂ 0:ℂ)),.ofBase (g.co.specialize (r.p₂ 2:ℂ)),
    ⟨p.tz,?_,?_⟩,.ofBase rx,.ofBase rd,.ofBase re,.ofBase rg,
    ⟨?_,?_,?_⟩,⟨?_,Reduces.zero O,?_⟩,⟨?_,Reduces.zero O,?_⟩,⟨?_,Reduces.zero O,?_⟩,
    ⟨Reduces.zero O,Reduces.zero O,?_⟩,⟨Reduces.zero O,g.st,?_⟩,⟨Reduces.zero O,s3,?_⟩⟩
  · simpa only [mul_zero] using (ri.neg.mul ra).mul s3
  · convert Reduces.zero O using 1
    unfold tilt
    linear_combination (turn i*realInclusion m.a/ρ)*z2
  · convert ri.mul (p.tz.sub rx) using 1
    ring
  · simpa only [mul_zero,zero_div] using (rl.mul g.st).div two (by norm_num)
  · convert p.v using 1
    rw [p.mul]
    unfold shift
    linear_combination -(realInclusion m.lam/2/ρ)*z1
  · convert ri.mul ((p.tz.pow 2).neg.sub rd) using 1
    ring
  · convert rf using 1
    rw [p.mul]
    unfold sh1
    ring
  · convert ri.mul ((two.mul (p.tz.pow 3)).sub re) using 1
    ring
  · convert rj using 1
    rw [p.mul]
    unfold sh2
    ring
  · convert ri.mul ((six.neg.mul (p.tz.pow 4)).sub rg) using 1
    ring
  · convert ro using 1
    rw [p.mul]
    unfold sh3
    ring
  · rw [mul_zero,sub_zero,sub_zero]
    exact p.q
  · rw [sub_zero,z1,sub_self,zero_div];exact Reduces.zero O
  · rw [sub_zero,z2,sub_self,zero_div];exact Reduces.zero O

end CommonTB
end QSR.Integration.Ord.AxisField.Lower
