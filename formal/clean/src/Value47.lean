import Center47
import Free47

/-! A place at arbitrarily large Dk with four other prescribed residues. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1700000

section General
variable {F : Type} [Field F] [Algebra ℂ F] (O : ValuationSubring F)

def Reduces (x : F) (v : ResidueField O) : Prop :=
    ∃ w : O, (w:F) = x ∧ residue O w = v

def ConstantsIn : Prop := ∀ c : ℂ, algebraMap ℂ F c ∈ O

noncomputable def putConstant {O : ValuationSubring F} (lo : ConstantsIn O) :
    ℂ →+* ResidueField O := (residue O).comp ((algebraMap ℂ F).codRestrict O lo)

variable {O}

theorem ConstantsIn.characteristic (lo : ConstantsIn O) : CharZero (ResidueField O) := by
  let G := putConstant lo
  refine ⟨fun n m eq => Nat.cast_injective (R:=ℂ) (G.injective ?_)⟩
  rwa [map_natCast,map_natCast]

theorem ConstantsIn.specialize (lo : ConstantsIn O) (x : ℂ) :
    Reduces O (algebraMap ℂ F x) (putConstant lo x) :=
  ⟨⟨_,lo x⟩,rfl,rfl⟩

theorem ConstantsIn.shift (lo : ConstantsIn O) {x : F} {c : ℂ}
    (h : ∃ w : O, (w:F) = x - algebraMap ℂ F c ∧ residue O w = 0) :
    Reduces O x (putConstant lo c) := by
  obtain ⟨w,e,z⟩ := h
  obtain ⟨b,q,r⟩ := lo.specialize c
  refine ⟨w+b,?_,by rw [map_add,z,r,zero_add]⟩
  change (w:F)+(b:F) = x
  rw [q,e,sub_add_cancel]

omit [Algebra ℂ F] in
theorem Reduces.unique {x : F} {u v : ResidueField O}
    (a : Reduces O x u) (b : Reduces O x v) : u = v := by
  obtain ⟨p,e,rfl⟩ := a
  obtain ⟨q,g,rfl⟩ := b
  exact congrArg (residue O) (Subtype.ext (e.trans g.symm))

end General

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

structure FastCenter (O : ValuationSubring K) : Prop where
  base : ConstantsIn O
  nonzero : δ (k h) ≠ 0
  curv : Reduces O (k h) 1
  shear : Reduces O (j h) 0
  small : Reduces O ((δ (k h))⁻¹) 0
  rate : Reduces O (δ (j h)) 0
  radial : Reduces O (f.s/(δ (k h))^3) (32 * (putConstant base (m.a:ℂ)⁻¹)^2)

theorem measured_center (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (high : 5 ≤ Algebra.trdeg ℂ (intrinsic h)) : ∃ O, FastCenter h f O := by
  obtain ⟨nz,ind⟩ := free_special h r f rows mf high
  let b : Fin 5 → ℂ := ![1,0,0,0,32*((m.a:ℂ)⁻¹)^2]
  obtain ⟨O,lo,at0⟩ := place_center ind b
  change ConstantsIn O at lo
  refine ⟨O,lo,nz,?_,?_,?_,?_,?_⟩
  · rw [← map_one (putConstant lo)]
    exact lo.shift (at0 0)
  · rw [← map_zero (putConstant lo)]
    exact lo.shift (at0 1)
  · rw [← map_zero (putConstant lo)]
    exact lo.shift (at0 2)
  · rw [← map_zero (putConstant lo)]
    exact lo.shift (at0 3)
  · have eq : putConstant lo (b 4) = 32 * (putConstant lo (m.a:ℂ)⁻¹)^2 := by
      change putConstant lo (32*((m.a:ℂ)⁻¹)^2) = _
      rw [map_mul,map_pow,map_ofNat]
    rw [← eq]
    exact lo.shift (at0 4)

end QSR.Integration.Ord.AxisField
