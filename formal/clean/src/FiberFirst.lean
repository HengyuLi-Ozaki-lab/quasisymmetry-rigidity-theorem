import Assembly16

/-! Complex coordinates of the first jet. The coefficients of the two
affine changes of velocity belong to the zeroth layer. The only inverse
in the complex coordinate change is the nonzero field element z. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField

variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k h : F}

structure Fiber (d : Derivation ℂ F F) (k h : F) where
  p : F
  q : F
  A : F
  B : F
  U : F
  V : F
  hA : A ∈ layer d k h 0
  hB : B ∈ layer d k h 0
  hU : U ∈ layer d k h 0
  hV : V ∈ layer d k h 0
  neA : A ≠ 0
  neB : B ≠ 0
  cross : A*(k^3*p/2) = B*p
  horizontal : k^3*p/2 = A*d k + U
  vertical : q = B*d h + V
  regular : (k^3*p/2)^2 + q^2 ≠ 0

namespace Fiber

def ii (F : Type*) [Field F] [Algebra ℂ F] := algebraMap ℂ F Complex.I

theorem ii_square (F : Type*) [Field F] [Algebra ℂ F] : ii F * ii F = -1 := by
  rw [ii,← map_mul,Complex.I_mul_I,map_neg,map_one]

theorem ii_mem (L : IntermediateField ℂ F) : ii F ∈ L := L.algebraMap_mem _

variable (f : Fiber d k h)

def x := k^3*f.p/2
def y := f.q
def z := f.x + ii F*f.y
def N := f.x^2 + f.y^2
def s := d f.N
def m := d f.z / f.z
def ell := d f.m

def first : Set F := {k,h,f.N,f.z}
def second : Set F := insert f.s (insert f.m f.first)
def third : Set F := insert f.ell f.second

theorem N_ne : f.N ≠ 0 := f.regular

theorem factor : f.N = f.z * (f.x - ii F * f.y) := by
  unfold N z
  linear_combination f.y^2 * ii_square F

theorem z_ne : f.z ≠ 0 := by
  intro hz
  exact f.N_ne (by rw [f.factor,hz,zero_mul])

theorem reflected : f.x - ii F * f.y = f.N / f.z := by
  rw [f.factor]
  field_simp [f.z_ne]

theorem first_le {L : IntermediateField ℂ F} :
    IntermediateField.adjoin ℂ f.first ≤ L ↔ k ∈ L ∧ h ∈ L ∧ f.N ∈ L ∧ f.z ∈ L := by
  simp [first,IntermediateField.adjoin_le_iff,Set.insert_subset_iff]

theorem second_le {L : IntermediateField ℂ F} :
    IntermediateField.adjoin ℂ f.second ≤ L ↔
    f.s ∈ L ∧ f.m ∈ L ∧ IntermediateField.adjoin ℂ f.first ≤ L := by
  simp only [second,IntermediateField.adjoin_le_iff,Set.insert_subset_iff]
  rfl

theorem third_le {L : IntermediateField ℂ F} :
    IntermediateField.adjoin ℂ f.third ≤ L ↔
    f.ell ∈ L ∧ IntermediateField.adjoin ℂ f.second ≤ L := by
  simp only [third,IntermediateField.adjoin_le_iff,Set.insert_subset_iff]
  rfl

theorem xy_mem : f.x ∈ layer d k h 1 ∧ f.y ∈ layer d k h 1 := by
  have le := layers_mono d k h (show 0 ≤ 1 by decide)
  have j := pair_mem d k h (show 1 ≤ 1 by decide)
  unfold x y
  rw [f.horizontal,f.vertical]
  exact ⟨add_mem (mul_mem (le f.hA) j.1) (le f.hU),add_mem (mul_mem (le f.hB) j.2) (le f.hV)⟩

theorem Nz_mem : f.N ∈ layer d k h 1 ∧ f.z ∈ layer d k h 1 := by
  have a := f.xy_mem
  exact ⟨add_mem (pow_mem a.1 2) (pow_mem a.2 2),add_mem a.1 (mul_mem (ii_mem _) a.2)⟩

variable [CharZero F]

theorem recover_xy {L : IntermediateField ℂ F} (hn : f.N ∈ L) (hz : f.z ∈ L) :
    f.x ∈ L ∧ f.y ∈ L := by
  have tw : (2:F) ∈ L := by simpa using L.natCast_mem 2
  have xeq : f.x = (f.z + f.N/f.z) / 2 := by rw [← f.reflected,z]; ring
  have yeq : f.y = -(ii F * (f.z - f.N/f.z)) / 2 := by
    rw [← f.reflected,z]
    linear_combination f.y * ii_square F
  exact ⟨xeq.symm ▸ div_mem (add_mem hz (div_mem hn hz)) tw,
    yeq.symm ▸ div_mem (neg_mem (mul_mem (ii_mem L) (sub_mem hz (div_mem hn hz)))) tw⟩

theorem first_eq : layer d k h 1 = IntermediateField.adjoin ℂ f.first := by
  let L := IntermediateField.adjoin ℂ f.first
  have hm := f.first_le.mp (le_refl L)
  have lo : layer d k h 0 ≤ L := by
    apply layer_le
    intro j hj
    have : j = 0 := by omega
    subst j
    exact ⟨hm.1,hm.2.1⟩
  have xy := f.recover_xy hm.2.2.1 hm.2.2.2
  have dk : d k = (f.x-f.U)/f.A := by
    rw [x,f.horizontal,add_sub_cancel_right,mul_div_cancel_left₀ _ f.neA]
  have dh : d h = (f.y-f.V)/f.B := by
    rw [y,f.vertical,add_sub_cancel_right,mul_div_cancel_left₀ _ f.neB]
  have ij := pair_mem d k h (show 0 ≤ 1 by decide)
  refine le_antisymm (layer_le d k h ?_) (f.first_le.mpr ⟨ij.1,ij.2,f.Nz_mem⟩)
  intro j hj
  interval_cases j
  · exact ⟨hm.1,hm.2.1⟩
  · change d k ∈ L ∧ d h ∈ L
    rw [dk,dh]
    exact ⟨div_mem (sub_mem xy.1 (lo f.hU)) (lo f.hA),
      div_mem (sub_mem xy.2 (lo f.hV)) (lo f.hB)⟩

end Fiber
end QSR.Integration.Ord.AxisField
