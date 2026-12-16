import ExpandAF
import FrameAF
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
namespace LastAF
open FaceZ





open EqualAD ConstAE SmallAB
variable {co : ConstantsIn O} {r : Remaining} {w x d t : ResidueField O}
  {ρ : K} {A B' C L ν D E : ResidueField O}

theorem drift (sk : Reduces O (k h)⁻¹ 0)
    (h0 : ConstantEnd h r co w x d t (-1)) (p : Outcome m r co w x d (-1) (2/3))
    (y : Frame h O ρ w A B' C L ν D E) :
    Reduces O ((δ (W h)+(q68 h+W h^2))/ρ) (2*putConstant co (m.a:ℂ)*L) := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nt := (div_ne_zero_iff.mp (h0.rt.nonzero h0.nt)).1
  obtain ⟨_,_,_,sv⟩ := readSmall sk h0 p
  have v := h0.rel
  simp only [map_neg,map_one] at v
  have ht : t^2= -1 := by linear_combination -v
  have rt := h0.rt.pow 2
  rw [ht] at rt
  have a := co.specialize (m.a:ℂ)
  have l := co.specialize (m.lam:ℂ)
  have sol := (rt.mul y.p.dv).mul
    ((((a.mul l).mul sv).sub (((a.pow 2).mul rt).mul (sv.pow 3))).sub ((num O 2).mul a))
  simp only [Nat.cast_ofNat] at sol
  convert sol using 1
  · rw [LiftAA.dw nt]
    have e : LiftAA.uA h*LiftAA.vA h=(torque h)⁻¹ := by
      unfold LiftAA.uA LiftAA.vA
      field_simp
      ring
    have u : LiftAA.uA h=(torque h/k h)^2*(torque h)⁻¹ := by
      unfold LiftAA.uA
      field_simp
      ring
    rw [mul_assoc ((realInclusion m.a)^2),show LiftAA.uA h^3*LiftAA.vA h^2 = LiftAA.uA h*(LiftAA.uA h*LiftAA.vA h)^2 by ring,
      e,u]
    have ofr (z:ℝ) : realInclusion z=algebraMap ℂ K (z:ℂ) := rfl
    simp only [ofr,div_eq_mul_inv]
    ring
  ring

theorem rate (co : ConstantsIn O) {s : K} (n : ρ≠0) (v : Reduces O (δ (s-2/3*W h)/ρ) D)
    (dw : Reduces O ((δ (W h)+(q68 h+W h^2))/ρ) E) :
    Reduces O ((δ s+2/3*(q68 h+W h^2))/ρ) (D+2/3*E) := by
  have k := co.specialize (2/3:ℂ)
  rw [map_div₀,map_ofNat,map_ofNat,map_div₀,map_ofNat,map_ofNat] at k
  have z := v.add (k.mul dw)
  have cd : δ (2/3)=0 := by
    simpa only [map_div₀,map_ofNat] using δ.map_algebraMap (2/3:ℂ)
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,cd,mul_zero,add_zero] at z
  convert z using 1
  field_simp
  <;> ring

theorem vars (sk : Reduces O (k h)⁻¹ 0)
    (h0 : ConstantEnd h r co w x d t (-1)) (p : Outcome m r co w x d (-1) (2/3))
    (y : Frame h O ρ w A B' C L ν D E) :
    let a := putConstant co (m.a:ℂ)
    let b := putConstant co (m.b:ℂ)
    Vars O ρ (q68 h) (W h) (X h) (speed h) ((torque h/k h)^2) (δ (X h)) (δ (speed h))
      (a*b) w A B' C (D+2/3*(2*a*L)) (E+2/3*(2*a*L)) := by
  have j := drift sk h0 p y
  refine ⟨y.p.nz,y.p.sm,(co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ)),h0.rw,
    y.p.dx,y.p.dy,y.p.dz,?_,?_⟩
  · exact rate co y.p.nz (s:=X h) y.dA j
  · exact rate co y.p.nz (s:=speed h) y.dB j

end LastAF
end QSR.Integration.Ord.AxisField.Lower
