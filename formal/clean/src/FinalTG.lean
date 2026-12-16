import FirstTG
import SecondTG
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
namespace CommonTG
open FaceZ





open Time0s Time0t EndW0r CommonTF CommonTB
variable {s z x E : K} {d y u0 : ResidueField O}


variable {V' S M : K} {a b q t κ : ResidueField O} {i : ℂ}

theorem Place.both (p : Place h O) (r : Remaining) (rows : FieldRows h r)
    (closed : intrinsic h = L h 3) (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (vk : Reduces O (k h) κ) (nk : κ≠0) : X h∈O ∧ torque h∈O := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  by_contra o
  obtain ⟨E,g⟩ := p.clock closed rank o
  obtain ⟨nx,sx,i,si,sv⟩ := p.shear r rows g o
  have mx := frame_x h
  have mv := (shiftMem h i).2.1
  obtain ⟨d,dx⟩ := EqualAD.datum _ (g.log _ mx)
  have pd := negative g mx nx sx dx
  have de : Reduces O (E*δ E/E) 1 := by
    rw [mul_div_cancel_left₀ _ g.ne]
    exact g.de
  by_cases iv : shift h i/E∈O
  · have ev : Reduces O (E/X h) 0 := by
      rw [div_eq_mul_inv]
      exact smulW1f g.se (as_member sx)
    obtain ⟨t,rt⟩ := EqualAD.datum _ iv
    have e : Reduces O (E/E) 1 := by rw [div_self g.ne];exact Reduces.one O
    obtain ⟨u,v⟩ := p.top r rows g vk nx sx dx si g.me g.ne ev de rt e
    exact stopNear pd nk (CommonTB.root (putConstant p.co) si) u v
  have nv : shift h i≠0 := by
    intro t
    exact iv (by rw [t,zero_div];exact O.zero_mem)
  have sev : Reduces O (E/shift h i) 0 := by
    rw [small_iff (div_ne_zero g.ne nv),inv_div]
    exact iv
  obtain ⟨y,dy⟩ := EqualAD.datum _ (g.log _ mv)
  have pv := positive g mv nv mx nx sv dy dx
  have pe := positive g g.me g.ne mv nv sev de dy
  have e : Reduces O (shift h i/shift h i) 1 := by rw [div_self nv];exact Reduces.one O
  exact stopFar pd pv pe (p.top r rows g vk nx sx dx si mv nv sv dy e sev).2

theorem atUnit (r : Remaining) (rows : FieldRows h r)
    (closed : intrinsic h = L h 3) (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (co : ConstantsIn O) (ik : Reduces O (k h) κ) (nz : κ ≠ 0) (ym : mass h∈O) :
    X h∈O ∧ torque h∈O ∧ δ (k h^2)∈O := by
  have mk := as_member ik
  have ki : (k h)⁻¹∈O := by
    simpa only [one_div] using as_member ((Reduces.one O).div ik nz)
  have nk : k h≠0 := ik.nonzero nz
  have mw : W h∈O := by
    have u := O.toSubring.mul_mem (O.pow_mem ki 2) ym
    change ((k h)⁻¹)^2*(k h^2*W h)∈O at u
    rwa [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 nk)] at u
  have p : Place h O := ⟨co,mk,ki,mw⟩
  obtain ⟨ix,it⟩ := p.both r rows closed rank ik nz
  refine ⟨ix,it,?_⟩
  have dk : δ (k h)=X h*k h := (div_mul_cancel₀ _ nk).symm
  rw [pow_two,Derivation.leibniz,smul_eq_mul,dk]
  have q := O.toSubring.mul_mem mk (O.toSubring.mul_mem ix mk)
  exact O.toSubring.add_mem q q

end CommonTG
end QSR.Integration.Ord.AxisField.Lower
