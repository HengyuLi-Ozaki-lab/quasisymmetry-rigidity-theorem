import Assembly19

/-! Local elimination of the two sections of FIBER §§3–4.
The three relations must hold in the local ring. Only the coefficient
matrix is reduced to the residue field. No reduced relation is lifted
back to an equality by assumption. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open IsLocalRing Matrix
variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- In the order e, l, m, the columns multiply the homogeneous scale and
the two displacement coordinates. The names A, B, C denote the three rows. -/
def sectionMatrix (A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ C₂ : R) : Matrix (Fin 3) (Fin 3) R :=
  !![A₀,A₁,A₂;B₀,B₁,B₂;C₀,C₁,C₂]

/-- A, B and ∂B split into linear combinations of e, l, m over the local
ring. The entries of these combinations need not belong to the base field. -/
def SectionLinear (e l m : R) (b f unit l₁ m₁ d g h : ResidueField R) : Prop :=
  ∃ A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ C₂ : R,
    A₀*e + A₁*l + A₂*m = 0 ∧
    B₀*e + B₁*l + B₂*m = 0 ∧
    C₀*e + C₁*l + C₂*m = 0 ∧
    residue R A₀ = -b*l₁ ∧ residue R A₁ = b ∧ residue R A₂ = 0 ∧
    residue R B₀ = -d*l₁ - f*m₁ ∧ residue R B₁ = d ∧ residue R B₂ = f ∧
    residue R C₀ = unit - g*l₁ - h*m₁ ∧ residue R C₁ = g ∧ residue R C₂ = h

def SectionRows (e l m : R) : Prop :=
  ∃ b f unit l₁ m₁ d g h : ResidueField R,
    b ≠ 0 ∧ f ≠ 0 ∧ unit ≠ 0 ∧ SectionLinear e l m b f unit l₁ m₁ d g h

variable {e l m A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ C₂ : R}
    {b f unit l₁ m₁ d g h : ResidueField R}

theorem section_det
    (a₀ : residue R A₀ = -b*l₁) (a₁ : residue R A₁ = b) (a₂ : residue R A₂ = 0)
    (b₀ : residue R B₀ = -d*l₁ - f*m₁) (b₁ : residue R B₁ = d) (b₂ : residue R B₂ = f)
    (c₀ : residue R C₀ = unit - g*l₁ - h*m₁) (c₁ : residue R C₁ = g) (c₂ : residue R C₂ = h) :
    residue R (sectionMatrix A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ C₂).det = b*f*unit := by
  rw [det_fin_three]
  change residue R (A₀*B₁*C₂ - A₀*B₂*C₁ - A₁*B₀*C₂ + A₁*B₂*C₀ +
    A₂*B₀*C₁ - A₂*B₁*C₀) = _
  simp only [map_sub,map_add,map_mul,a₀,a₁,a₂,b₀,b₁,b₂,c₀,c₁,c₂]
  ring

theorem section_unit (hb : b ≠ 0) (hf : f ≠ 0) (hu : unit ≠ 0)
    (a₀ : residue R A₀ = -b*l₁) (a₁ : residue R A₁ = b) (a₂ : residue R A₂ = 0)
    (b₀ : residue R B₀ = -d*l₁ - f*m₁) (b₁ : residue R B₁ = d) (b₂ : residue R B₂ = f)
    (c₀ : residue R C₀ = unit - g*l₁ - h*m₁) (c₁ : residue R C₁ = g) (c₂ : residue R C₂ = h) :
    IsUnit (sectionMatrix A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ C₂).det := by
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [section_det a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂]
  exact mul_ne_zero (mul_ne_zero hb hf) hu

theorem SectionLinear.rows (H : SectionLinear e l m b f unit l₁ m₁ d g h)
    (hb : b ≠ 0) (hf : f ≠ 0) (hu : unit ≠ 0) : SectionRows e l m :=
  ⟨b,f,unit,l₁,m₁,d,g,h,hb,hf,hu,H⟩

theorem SectionRows.all_zero (H : SectionRows e l m) : e = 0 ∧ l = 0 ∧ m = 0 := by
  obtain ⟨b,f,unit,l₁,m₁,d,g,h,hb,hf,hu,
    A₀,A₁,A₂,B₀,B₁,B₂,C₀,C₁,C₂,A,B,C,a₀,a₁,a₂,b₀,b₁,b₂,c₀,c₁,c₂⟩ := H
  let M := sectionMatrix A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ C₂
  have det : IsUnit M.det := section_unit hb hf hu a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂
  have inj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).mpr det)
  have eq : M *ᵥ ![e,l,m] = 0 := by
    funext i
    fin_cases i <;> simp [M,sectionMatrix,mulVec,dotProduct,Fin.sum_univ_three,A,B,C]
  have z : (![e,l,m] : Fin 3 → R) = 0 := inj (eq.trans (Matrix.mulVec_zero M).symm)
  exact ⟨congrFun z 0,congrFun z 1,congrFun z 2⟩

theorem SectionRows.zero (H : SectionRows e l m) : e = 0 := H.all_zero.1

/-- The exact three nonzero coefficients at either section, with the
coordinates of that section. Other entries and both slopes remain free. -/
def FiberSection (e l m : R) (N s a k z l₁ m₁ d g h : ResidueField R) : Prop :=
  SectionLinear e l m (-2*N^2*s^2) (4*a*N^2*s^3/(k^2*z))
    (3*N^2*a^2*s^4/(32*k^4*z^2)) l₁ m₁ d g h

variable {N s a k z : ResidueField R} [CharZero (ResidueField R)]

theorem FiberSection.rows (H : FiberSection e l m N s a k z l₁ m₁ d g h)
    (hN : N ≠ 0) (hs : s ≠ 0) (ha : a ≠ 0) (hk : k ≠ 0) (hz : z ≠ 0) :
    SectionRows e l m := by
  unfold FiberSection at H
  apply H.rows <;> norm_num [div_eq_zero_iff,mul_eq_zero,hN,hs,ha,hk,hz]

theorem section_fiber (hN : N ≠ 0) (hs : s ≠ 0) (ha : a ≠ 0) (hk : k ≠ 0) (hz : z ≠ 0)
    (H : FiberSection e l m N s a k z l₁ m₁ d g h) : e = 0 :=
  (H.rows hN hs ha hk hz).zero

end QSR.Integration.Ord.AxisField
