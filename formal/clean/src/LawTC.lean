import PhysicalTC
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
namespace CommonTC
open FaceZ





variable {η : K} {R Z V₀ T : ResidueField O}

theorem read (r : Remaining) (rows : FieldRows h r) (g : ClockW0j h O η R)
    (rw : Reduces O (η*W h) (-R)) (rz : Reduces O (X h/k h) Z)
    (rv : Reduces O ((k h)⁻¹*V76 h) V₀) :
    forceW0m m r=0 ∧ level m r g.co R Z V₀=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have p := fifth r rows g rw rz rv
  rw [zpow_ofNat,zpow_ofNat] at p
  have q := smulW1f g.te (as_member p)
  have f : Reduces O (realInclusion (forceW0m m r)) _ := g.co.specialize (forceW0m m r:ℂ)
  have small : Reduces O (-((η*W h)^3*realInclusion (forceW0m m r))) 0 := by
    convert q using 1
    change _ = η*(η^4*(X h/k h)^2*(0-k h^2*W h^3*realInclusion (forceW0m m r)))
    rw [show (η^4*(X h/k h)^2) = η^2/k h^2 from by
      rw [div_pow,←mul_div_assoc,show η^4=η^2*η^2 by ring,mul_assoc,←mul_pow,g.one,
        one_pow,mul_one]]
    field_simp
    <;> ring
  have nf := (((rw.pow 3).mul f).neg).unique small
  have z := (mul_eq_zero.mp (neg_eq_zero.mp nf)).resolve_left
    (pow_ne_zero 3 (neg_ne_zero.mpr (nonzeroIW1i g.pos)))
  have w := Complex.ofReal_eq_zero.mp ((map_eq_zero_iff (putConstant g.co)
    (putConstant g.co).injective).mp z)
  rw [w,map_zero,mul_zero,sub_zero,mul_zero] at p
  exact ⟨w,p.unique (Reduces.zero O)⟩

theorem regard (g : ClockW0j h O η R) (rt : Reduces O ((k h)⁻¹*torque h) T) :
    Reduces O ((k h)⁻¹*V76 h) (-2*putConstant g.co (m.a:ℂ)*T) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  let A := algebraMap ℂ K (m.a:ℂ)
  let τ := inc (torsion h)
  have s : V76 h+2*A*τ = A*algebraMap ℂ K (m.lam:ℂ) - A^2*((k h)⁻¹)^2 := by
    dsimp [V76,S74,q68,A,τ]
    have z := shear_law h
    unfold U at z
    dsimp only at z
    field_simp at z ⊢
    apply mul_left_cancel₀ (pow_ne_zero 4 nk)
    linear_combination z
  have two : Reduces O 2 2 := by simpa only [Nat.cast_ofNat] using EqualAD.numV O 2
  have ma : A∈O := g.co (m.a:ℂ)
  have u := smulW1f g.st (O.toSubring.sub_mem (O.toSubring.mul_mem ma (g.co (m.lam:ℂ)))
    (O.toSubring.mul_mem (O.pow_mem ma 2) (O.pow_mem (as_member g.st) 2)))
  have a : Reduces O A (putConstant g.co (m.a:ℂ)) := g.co.specialize _
  have z : Reduces O ((k h)⁻¹*τ) T := rt
  convert u.sub ((two.mul a).mul z) using 1
  · linear_combination (k h)⁻¹*s
  ring

theorem Law (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (kout : k h∉O) (wout : W h∉O) (ix : X h/k h∈O) :
    forceW0m m r=0 ∧ ∃ R Z T : ResidueField O,
      ClockW0j h O (X h)⁻¹ R ∧ Reduces O ((X h)⁻¹*W h) (-R) ∧
      Reduces O (X h/k h) Z ∧ Reduces O ((k h)⁻¹*torque h) T ∧
      CommonTA.Classification h O (X h)⁻¹ R (putConstant co (CommonTA.labelTA m r)) ∧
      level m r co R Z (-2*putConstant co (m.a:ℂ)*T)=0 := by
  have xo : X h∉O := by
    rcases ends O co kout with v|v
    · obtain ⟨_,_,_,w,_⟩ := v;exact (wout (as_member w)).elim
    exact v.1
  obtain ⟨R,g,rw,v⟩ := CommonTA.actual r rows ends co kout wout
  obtain ⟨Z,rz⟩ := EqualAD.datum _ ix
  have z := rz
  rw [div_eq_inv_mul] at z
  obtain ⟨T,rt,_⟩ := CommonTA.down r rows g (boundsW0k h r rows ends O co kout xo).1 rw z
  have p := read r rows g rw rz (regard g rt)
  exact ⟨p.1,R,Z,T,g,rw,rz,rt,v,p.2⟩

end CommonTC
end QSR.Integration.Ord.AxisField.Lower
