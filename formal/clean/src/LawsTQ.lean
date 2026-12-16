import CoreTQ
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
namespace CommonTQ
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL Normal0as
open Scale0at (deriv)
variable {χ t : ℂ} {r : Remaining}
variable {s z : K} {j : ℕ} {d A B₀ C V₀ : ResidueField O}

open CommonTF (coeff frame_x)
open Taylor0av (track prod sc power)
variable {v u0 l τ : ℕ→ResidueField O}

theorem Taylor.pulse (a : Taylor h O v u0 l τ) (g : Scene h r O χ t) :
    flowV (labels g.co m r) v u0 τ=0 := by
  have c := speed g.clock
  have m0 := Taylor0av.constant (D:=deriv (eps h)) g.co (m.a:ℂ)
  have m1 := Taylor0av.constant (D:=deriv (eps h)) g.co (m.b:ℂ)
  have m2 := Taylor0av.constant (D:=deriv (eps h)) g.co (m.lam:ℂ)
  have y : Taylor0av.Jet O (deriv (eps h)) 2 (sc 2) := by
    simpa only [Nat.cast_ofNat] using Taylor0av.natural (D:=deriv (eps h)) g.co 2
  have E := Taylor0av.time c
  have q0 := ((a.Vval.sub (Taylor0av.one g.co)).sub
    ((m0.mul m1).mul (E.pow g.co 2))).mul (a.Uval.pow g.co 2)
  have q1 := ((m0.mul ((m2.mul E).sub (y.mul a.Tval))).mul (E.pow g.co 3)).mul a.Uval
  have q2 := (m0.pow g.co 2).mul (E.pow g.co 6)
  exact ((q0.add q1).sub q2).null g.co (CommonTQ.pulse (eps h) g.part rfl)

theorem Taylor.velocity (a : Taylor h O v u0 l τ) (g : Scene h r O χ t) :
    flowU v u0 l=0 := by
  have c := speed g.clock
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have y : Taylor0av.Jet O (deriv (eps h)) 2 (sc 2) := by
    simpa only [Nat.cast_ofNat] using Taylor0av.natural (D:=deriv (eps h)) g.co 2
  have g0 := a.Vval.mul (a.Uval.euler c (mul_mem (pow_mem c.ms _) (pow_mem mk _)))
  have g1 := (y.mul (a.Vval.add a.Xval)).mul a.Uval
  apply (g0.sub g1).null g.co
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=X h*k h := (div_mul_cancel₀ _ nk).symm
  have nv := g.clock.de.nonzero one_ne_zero
  have dv (x : K) : δ (eps h)*deriv (eps h) x=δ x := mul_inv_cancel_left₀ nv _
  rw [mul_left_comm,dv,Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_pow]
  simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,pow_one,dk]
  ring

theorem Taylor.laws (a : Taylor h O v u0 l τ) (g : Scene h r O χ t) (rows : FieldRows h r)
    (dead : forceW0m m r=0) :
    Laws (labels g.co m r) v u0 l τ (putConstant g.co (extraF m r:ℂ))
      (putConstant g.co χ) (putConstant g.co t) := by
  have c := speed g.clock
  have R := image_ok g.co (a.grid g) exactR
  have H := image_ok g.co (a.grid g) exactH
  have G := image_ok g.co (a.grid g) exactG
  have F := image_ok g.co (a.grid g) exactF
  refine ⟨a.Vval.head.unique g.clock.de,a.Uval.head.unique g.ru,a.Xval.head.unique g.rx,
    a.Tval.head.unique g.rt,a.pulse g,a.velocity g,R.2.null g.co (actualR r rows _),
    H.2.null g.co (actualH r rows _),?_,?_⟩
  · exact vanish_jet c g.clock.ne G.1 (actualG g rows dead) G.2
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have mU := mul_mem (pow_mem c.ms 2) (pow_mem mk 2)
  have ex : realInclusion (extraF m r)∈intrinsic h := (intrinsic h).algebraMap_mem _
  have mF := add_mem F.1 (mul_mem (mul_mem (pow_mem c.ms 3) (pow_mem mU 2)) ex)
  have tail := (((Taylor0av.time c).pow g.co 3).mul (a.Uval.pow g.co 2)).mul
    (Taylor0av.constant g.co (extraF m r:ℂ))
  exact vanish_jet c g.clock.ne mF (actualF g rows) (F.2.add tail)

end CommonTQ
end QSR.Integration.Ord.AxisField.Lower
