import Final0x
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O} {w x : ResidueField O}

abbrev c (z : ℂ) : K := algebraMap ℂ K z

theorem no_pivot (v : Time0u.Base h O co w) (rx : Reduces O (X h) x) (nx : x≠0)
    (u : K) (mu : u∈intrinsic h) (du : δ u∈O) : Reduces O (δ u) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  by_cases m : u∈O
  · exact v.still u mu m
  have n : u≠0 := fun e => m (e.symm ▸ O.zero_mem)
  have q : Reduces O u⁻¹ 0 := (small_iff (inv_ne_zero n)).mpr (by rwa [inv_inv])
  have s : Reduces O (δ u⁻¹/u⁻¹) 0 := by
    have a := (smulW1f q du).neg
    rw [neg_zero] at a
    convert a using 1
    rw [Derivation.leibniz_inv,smul_eq_mul]
    field_simp
    ring
  obtain ⟨r,hr,z⟩ := v.strict (inv_mem mu) (inv_ne_zero n) q s rx
  exact (mul_ne_zero (neg_ne_zero.mpr (Rat.cast_ne_zero.mpr hr.ne')) nx z.symm).elim

noncomputable def discarded (h : Ready u m) {O : ValuationSubring K} (co : ConstantsIn O) :
    Submodule ℂ K where
  carrier := {x | ∃ z∈intrinsic h, Reduces O (x-δ z) 0}
  zero_mem' := ⟨0,zero_mem _,by rw [map_zero,sub_zero];exact Reduces.zero O⟩
  add_mem' := by
    rintro x y ⟨z,mz,hz⟩ ⟨v,mv,hv⟩
    refine ⟨z+v,add_mem mz mv,?_⟩
    rw [map_add,add_sub_add_comm]
    exact saddW1f hz hv
  smul_mem' := by
    rintro b x ⟨z,mz,hz⟩
    have mb : b • z∈intrinsic h := by
      rw [Algebra.smul_def]
      exact mul_mem ((intrinsic h).algebraMap_mem b) mz
    refine ⟨b • z,mb,?_⟩
    rw [Derivation.map_smul,←smul_sub,Algebra.smul_def,mul_comm]
    exact smulW1f hz (co b)

/-- A linear coefficient reader. It agrees with reduction on lifted constants
and kills derivatives on the intrinsic subfield, including derivatives of poles. -/
structure Projection (h : Ready u m) (O : ValuationSubring K) where
  read : K →ₗ[ℂ] ℂ
  norm : read 1=1
  tiny : ∀ {z}, Reduces O z 0 → read z=0
  kill : ∀ {z}, z∈intrinsic h → read (δ z)=0

theorem projection (v : Time0u.Base h O co w) (rx : Reduces O (X h) x) (nx : x≠0) :
    Nonempty (Projection h O) := by
  let M := discarded h co
  have no : (1:K)∉M := by
    rintro ⟨z,mz,rz⟩
    have d : δ z∈O := by
      have u := O.toSubring.sub_mem O.one_mem (as_member rz)
      rwa [sub_sub_cancel] at u
    have rr := saddW1f rz (no_pivot v rx nx z mz d)
    rw [sub_add_cancel] at rr
    exact one_ne_zero ((Reduces.one O).unique rr)
  obtain ⟨f,nf,ker⟩ := Submodule.exists_dual_map_eq_bot_of_nmem no inferInstance
  let F := (f 1)⁻¹ • f
  have zero (z : K) (mz : z∈M) : F z=0 := by
    have z0 : f z ∈ M.map f := ⟨z,mz,rfl⟩
    rw [ker,Submodule.mem_bot] at z0
    exact (show (f 1)⁻¹ • f z=0 by rw [z0,smul_zero])
  refine ⟨F,show (f 1)⁻¹ * f 1=1 from inv_mul_cancel₀ nf,?_,?_⟩
  · intro z rz
    exact zero z ⟨0,zero_mem _,by rwa [map_zero,sub_zero]⟩
  · intro z mz
    exact zero (δ z) ⟨z,mz,by rw [sub_self];exact Reduces.zero O⟩

variable (f : Projection h O)

theorem Projection.scale (a : ℂ) (z : K) : f.read (c a*z) = a*f.read z := by
  rw [show c a*z=a • z from (Algebra.smul_def a z).symm,map_smul,smul_eq_mul]

theorem Projection.constant (a : ℂ) : f.read (c a)=a := by
  simpa only [mul_one,f.norm] using f.scale a 1

theorem Projection.move {z y : K} (r : Reduces O (z-y) 0) : f.read z=f.read y :=
  sub_eq_zero.mp ((map_sub f.read z y).symm.trans (f.tiny r))

end QSR.Integration.Ord.AxisField.Lower.FastGe
