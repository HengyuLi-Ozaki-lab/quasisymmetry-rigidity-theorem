import EquationW4d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {t x z p A μ ν g : K} {O : ValuationSubring K} {σ : ℕ → K}
variable {u v w : ResidueField O}

theorem readJet (nt : t ≠ 0) (h : Tiny134 O t (x-t*z)) (rz : Reduces O z v) :
    Reduces O (x/t) v := by
  unfold Tiny134 at h
  rw [sub_div,mul_div_cancel_left₀ _ nt] at h
  simpa only [sub_add_cancel,zero_add] using h.add rz

theorem asProd (nt : t ≠ 0) (na : A ≠ 0)
    (gp : Reduces O g (-1)) (pp : Reduces O (p/(A*t)) u) (xx : Reduces O (x/A) v)
    (eq : p*(g*x) = t*μ) : Reduces O (μ/A^2) (-(u*v)) := by
  have h := gp.mul (pp.mul xx)
  rw [neg_one_mul] at h
  rw [show μ/A^2 = g*(p/(A*t)*(x/A)) by
    field_simp [na,nt]
    linear_combination -A^2*eq]
  exact h

theorem asProd' (nt : t ≠ 0) (na : A ≠ 0)
    (gp : Reduces O g (-1)) (pp : Reduces O (p/A) u) (xx : Reduces O (x/(A*t)) v)
    (eq : p*(g*x) = t*μ) : Reduces O (μ/A^2) (-(u*v)) := by
  have h := gp.mul (pp.mul xx)
  rw [neg_one_mul] at h
  rw [show μ/A^2 = g*(p/A*(x/(A*t))) by
    field_simp [na,nt]
    linear_combination -A^2*eq]
  exact h

noncomputable def Faces (O : ValuationSubring K) (σ : ℕ → K) (m n : ResidueField O) : Prop :=
  ∃ γ j k l : ResidueField O, γ ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 ∧
    Reduces O (force140 σ) γ ∧ Reduces O (jetPW4a σ) j ∧
    Reduces O (jetXW4a σ) k ∧ Reduces O (jetVW4a σ) l ∧
    ((FirstW4a O σ γ ∧ GraphZeroW4a O σ ∧ m = 0 ∧ n = -(j*γ)) ∨
     (SecondW4a O σ γ ∧ GraphOneW4a O σ ∧ m = -(γ/2*(k/2+l)) ∧ n = -(γ/2*(k/2))))

theorem faces (co : ConstantsIn O) (c : Base139 O σ)
    (gr : GraphW4a O σ) (un : UnitsW4a O σ)
    (em : pc.eval σ*xi.eval σ=σ 13*μ) (en : pc.eval σ*zc.eval σ=σ 13*ν) :
    ∃ m n : ResidueField O, Faces O σ m n ∧ n ≠ 0 ∧
      Reduces O (μ/(σ 9)^2) m ∧ Reduces O (ν/(σ 9)^2) n := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨_,_,_,γ,ng,rg,ca⟩ := gr
  obtain ⟨j,k,l,nj,nk,nl,rj,rk,rl⟩ := un
  have nt := mul_ne_zero c.ng c.nz
  rcases ca with ⟨a,b⟩|⟨a,b⟩
  · have pp := readJet nt b.1 rj
    have xx := a.1.add a.2.1
    rw [←add_div,add_neg_cancel] at xx
    have zm := asProd c.nz c.ng c.gv pp xx em
    have zn := asProd c.nz c.ng c.gv pp a.1 en
    rw [mul_zero,neg_zero] at zm
    exact ⟨_,_,⟨γ,j,k,l,ng,nj,nk,nl,rg,rj,rk,rl,.inl ⟨a,b,rfl,rfl⟩⟩,
      neg_ne_zero.mpr (mul_ne_zero nj ng),zm,zn⟩
  · have two : Reduces O 2 2 := by simpa using coef136 co 2
    have rx := (readJet nt b.1.1 rk).div two (by norm_num)
    rw [show 2*coreX140.eval σ/(σ 9*σ 13)/2=coreX140.eval σ/(σ 9*σ 13) by ring] at rx
    have xx := rx.add (readJet nt b.1.2 rl)
    rw [←add_div] at xx
    have zm := asProd' c.nz c.ng c.gv a.2.2.2 xx em
    have zn := asProd' c.nz c.ng c.gv a.2.2.2 rx en
    exact ⟨_,_,⟨γ,j,k,l,ng,nj,nk,nl,rg,rj,rk,rl,.inr ⟨a,b,rfl,rfl⟩⟩,
      neg_ne_zero.mpr (mul_ne_zero (div_ne_zero ng (by norm_num)) (div_ne_zero nk (by norm_num))),zm,zn⟩

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

