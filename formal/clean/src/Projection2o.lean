import Final2n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 170000
attribute [local instance] czW1f

variable {Ω : Set V} {B₁ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₁ Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R p t w A J X Y B Dx Dy DDy W1 : K}
variable {p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ : ResidueField O}
variable (c : Dynamics2l h O η R p t w A J X Y B Dx Dy DDy W1 p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀)

variable {P₁ H₁ G₁ W₀ : ResidueField O}

noncomputable def Projection2o (h : Ready u m) (O : ValuationSubring K) (η R o s : K)
    (p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ W₀ P₁ H₁ G₁ : ResidueField O) : Prop :=
  ∃ dP dO : ResidueField O,
    let X₁ := traceX2l p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ W₀ P₁ H₁ dP
    let O₁ := traceO2l p₀ P₁ H₁ G₁ X₁
    let S₁ := traceR2l p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ W₀ P₁ X₁ dO
    Pair74 h O η (R*R) P₁ dP ∧ Pair74 h O η (R*R) O₁ dO ∧
    Reduces O (R*R*o) O₁ ∧ Reduces O (R*R*s) S₁

include c in
theorem projection2o (rw1 : Reduces O W1 W₀) (eq : R*η=1)
    (hP : Reduces O (R*rowP2k p t w A J (R*X) (R*Y) (R*B) 1 (R*Dx) (R*Dy) (R*DDy)) P₁)
    (hH : Reduces O (R*rowH2k p t w A J (R*X) (R*Y) (R*B) 1 (R*Dx) (R*Dy) (R*DDy)) H₁)
    (hG : Reduces O (R*rowG2k p t w A J (R*X) (R*Y) (R*B) 1 (R*Dx) (R*Dy) (R*DDy)) G₁) :
    Projection2o h O η R (obs2k p t w A J X Y B η) (rOne2k p t w A J X Y B η) p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ W₀ P₁ H₁ G₁ := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have num (i : ℕ) : Reduces O (i:K) i := by simpa only [map_natCast] using c.co.specialize (i:ℂ)
  have rp : Reduces O (R*R*(rowP2k p t w A J X Y B η Dx Dy DDy)) P₁ := by
    have el : R*R*(rowP2k p t w A J X Y B η Dx Dy DDy) =
        R*rowP2k p t w A J (R*X) (R*Y) (R*B) (R*η) (R*Dx) (R*Dy) (R*DDy) := by
      unfold rowP2k
      ring
    rw [el,eq]
    exact hP
  have rh : Reduces O (R*R*(rowH2k p t w A J X Y B η Dx Dy DDy)) H₁ := by
    have el : R*R*(rowH2k p t w A J X Y B η Dx Dy DDy) =
        R*rowH2k p t w A J (R*X) (R*Y) (R*B) (R*η) (R*Dx) (R*Dy) (R*DDy) := by
      unfold rowH2k
      ring
    rw [el,eq]
    exact hH
  have rg : Reduces O (R*R*(rowG2k p t w A J X Y B η Dx Dy DDy)) G₁ := by
    have el : R*R*(rowG2k p t w A J X Y B η Dx Dy DDy) =
        R*rowG2k p t w A J (R*X) (R*Y) (R*B) (R*η) (R*Dx) (R*Dy) (R*DDy) := by
      unfold rowG2k
      ring
    rw [el,eq]
    exact hG
  obtain ⟨dP,hp⟩ := getRate2l c.g (tickX2l c).mem rp
  have x := nextX2l c rp rh rw1 hp
  have r := nextO2l c rp rh rg x
  obtain ⟨dO,ho⟩ := getRate2l c.g (tickR2l c).mem r
  have s := nextR2l c rp x r rw1 ho
  exact ⟨dP,dO,hp,ho,r,s⟩

end QSR.Integration.Ord.AxisField.Lower
