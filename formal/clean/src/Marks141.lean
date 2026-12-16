import Assembly140
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {s t x y : K}

def Marks141 (O : ValuationSubring K) (σ : ℕ → K) : Prop :=
  ∃ γ : ResidueField O, γ ≠ 0 ∧ Reduces O (force140 σ) γ ∧
    ((Reduces O (coreX140.eval σ/σ 9) γ ∧ Reduces O (coreV140.eval σ/σ 9) (-γ) ∧
      Reduces O (coreB140.eval σ/σ 9) γ ∧ Reduces O (coreP140.eval σ/σ 9) 0) ∨
     (Reduces O (coreX140.eval σ/σ 9) 0 ∧ Reduces O (coreV140.eval σ/σ 9) 0 ∧
      Reduces O (coreB140.eval σ/σ 9) (-(γ/2)) ∧ Reduces O (coreP140.eval σ/σ 9) (γ/2)))

theorem marks141 (co : ConstantsIn O) (c : Base139 O σ) (lim : Limits140 O σ)
    {γ : ResidueField O} (ng : γ ≠ 0) (rg : Reduces O (force140 σ) γ) : Marks141 O σ := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨mx,mv,mb,mp,eq,rel,_,alt⟩ := lim
  have res (x : K) (hx : x ∈ O) : ∃ t : ResidueField O, Reduces O x t :=
    ⟨_,Reduces.self (⟨x,hx⟩ : O)⟩
  obtain ⟨x,rx⟩ := res _ mx
  obtain ⟨v,rv⟩ := res _ mv
  obtain ⟨b,rb⟩ := res _ mb
  obtain ⟨p,rp⟩ := res _ mp
  have hp : p = -1*v-b := by
    apply rp.unique
    rw [scaleP140,sub_div,mul_div_assoc]
    exact (c.gv.mul rv).sub rb
  unfold Tiny134 at eq rel alt
  rw [add_div] at eq
  have hx := (rx.add rv).unique eq
  rw [sub_div,sub_div,mul_div_assoc,mul_div_assoc,mul_div_cancel_left₀ _ c.ng] at rel
  have hl : 3*x-2*b-γ = 0 := by
    have k := ((((coef136 co 3).mul rx).sub ((coef136 co 2).mul rb)).sub rg)
    norm_num at k
    exact k.unique rel
  refine ⟨γ,ng,rg,?_⟩
  rcases alt with z|z
  · have p0 := rp.unique z
    have ex : x=γ := by linear_combination hl - 2*hx + 2*hp - 2*p0
    have ev : v= -γ := by linear_combination hx - ex
    have eb : b=γ := by linear_combination hp - p0 - ev
    rw [ex] at rx
    rw [ev] at rv
    rw [eb] at rb
    exact .inl ⟨rx,rv,rb,z⟩
  · have x0 := rx.unique z
    have ev : v=0 := by linear_combination hx - x0
    have eb : b= -(γ/2) := by linear_combination -1/2*hl + 3/2*x0
    have ep : p=γ/2 := by linear_combination hp - ev - eb
    rw [ev] at rv
    rw [eb] at rb
    rw [ep] at rp
    exact .inr ⟨z,rv,rb,rp⟩

end QSR.Integration.Ord.AxisField.Lower
