import NextX2l
import NextO2l
import NextR2l
import NextS2l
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

noncomputable def Projection2l (h : Ready u m) (O : ValuationSubring K) (η R : K)
    (p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ W₀ P₁ H₁ G₁ : ResidueField O) : Prop :=
  ∃ dP dO dS : ResidueField O,
    let X₁ := traceX2l p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ W₀ P₁ H₁ dP
    let O₁ := traceO2l p₀ P₁ H₁ G₁ X₁
    let S₁ := traceR2l p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ W₀ P₁ X₁ dO
    let T₁ := traceS2l p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ W₀ P₁ X₁ dS
    Pair74 h O η (R*R) P₁ dP ∧ Pair74 h O η (R*R) O₁ dO ∧
    Pair74 h O η (R*R) S₁ dS ∧
    8*(2*p₀^3+15*p₀^2+12*p₀+4)*O₁+(9*p₀^2+70*p₀+32)*S₁+(p₀+8)*T₁=0

theorem getRate2l {x M : K} {v : ResidueField O} (g : Tangent69 h O η)
    (i : x∈intrinsic h) (r : Reduces O (M*x) v) : ∃ d, Pair74 h O η M v d := by
  rw [←inv_inv M] at r ⊢
  obtain ⟨d,_,e⟩ := scaledPair2j g i r
  exact ⟨d,e⟩

include c in
theorem projection2l (rw1 : Reduces O W1 W₀) (eq : R*η=1)
    (hP : Reduces O (R*rowP2k p t w A J (R*X) (R*Y) (R*B) 1 (R*Dx) (R*Dy) (R*DDy)) P₁)
    (hH : Reduces O (R*rowH2k p t w A J (R*X) (R*Y) (R*B) 1 (R*Dx) (R*Dy) (R*DDy)) H₁)
    (hG : Reduces O (R*rowG2k p t w A J (R*X) (R*Y) (R*B) 1 (R*Dx) (R*Dy) (R*DDy)) G₁) :
    Projection2l h O η R p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ W₀ P₁ H₁ G₁ := by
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
  obtain ⟨dS,hs⟩ := getRate2l c.g (tickS2l c).mem s
  have u := nextS2l c rp x s rw1 hs
  refine ⟨dP,dO,dS,hp,ho,hs,?_⟩
  have d := (((((((num 16).mul c.rp).mul (c.rp.mul c.rp)).add ((num 120).mul (c.rp.mul c.rp))).add (((num 96).mul c.rp).add (num 32))).mul r).add ((((num 9).mul (c.rp.mul c.rp)).add (((num 70).mul c.rp).add (num 32))).mul s)).add ((((num 1).mul c.rp).add (num 8)).mul u)
  simp only [Nat.cast_ofNat,Nat.cast_one] at d
  unfold obs2k rOne2k rTwo2k at d
  refine Reduces.unique (O:=O) (x:=0) ?_ (Reduces.zero O)
  convert d using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
