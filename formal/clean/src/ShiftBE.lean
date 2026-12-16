import NormalBE
import UnmoveBE
import AmountsBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE

open CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R S T : K} {σ : ℕ → K}

variable {α β γ ω θ δ : ResidueField O}

theorem transport {x y t : K} {a b : ResidueField O} (nr : R≠0)
    (u : Reduces O (x/(t*R)) a) (v : Reduces O (y/R) b) (nb : b≠0) :
    Reduces O (x/(t*y)) (a/b) := by
  have z := u.div v nb
  rwa [←div_div,div_div_div_cancel_right₀ nr,div_div] at z

theorem normalized (st : Stage O (ρ^2) σ)
    (h : Profile O σ ρ R S α β γ ω θ δ) (v : Bound O σ ρ R S)
    (sr : Reduces O R 0) (sm : S∈O) (e : ρ=coreBB σ) (u : Reduced O σ ρ R S) :
    Centered O (normal σ ρ) ∧ Ratios O ρ R S (normal σ ρ 13) (normal σ ρ 10) := by
  letI : CharZero (ResidueField O) := st.co.characteristic
  have key := h.equations v (toBounds v sr sm st.mem u) sr e
  obtain ⟨ax,ct,yv,zv,av⟩ := key.solve h.first h.last
  let X := σ 10/ρ
  have hx : Reduces O (X/R) α := by change Reduces O (σ 10/ρ/R) α;rw [div_div];exact h.x
  have nX := (div_ne_zero_iff.mp (hx.nonzero ax)).1
  have vr : Reduces O X 0 := by
    have z := hx.mul sr
    rwa [div_mul_cancel₀ _ v.nr,mul_zero] at z
  have v9 : Reduces O (normal σ ρ 9) (-2) := by
    have z := (CubicI.num O 4).mul (transport v.nr h.a hx ax)
    simp only [Nat.cast_ofNat,←mul_div_assoc,av] at z
    exact z
  have v11 : Reduces O (normal σ ρ 11) 4 := by
    rw [←yv]
    exact transport v.nr h.y hx ax
  have v12 : Reduces O (normal σ ρ 12) (-4) := by
    have z := (CubicI.num O 4).mul (transport v.nr h.z hx ax)
    simp only [Nat.cast_ofNat,←mul_div_assoc,zv] at z
    exact z
  have v13 : Reduces O (normal σ ρ 13) 0 := by
    have z := st.u.div (CubicI.num O 2) (by norm_num)
    rw [zero_div] at z
    exact z
  have mn : ∀ j, normal σ ρ j∈O := by
    intro j
    by_cases h9 : j=9
    · subst j;exact as_member v9
    by_cases h10 : j=10
    · subst j;exact as_member vr
    by_cases h11 : j=11
    · subst j;exact as_member v11
    by_cases h12 : j=12
    · subst j;exact as_member v12
    by_cases h13 : j=13
    · subst j;exact as_member v13
    simp only [normal,if_neg h9,if_neg h10,if_neg h11,if_neg h12,if_neg h13]
    exact st.mem _
  have np := v.at₀.nr
  have nt : σ 13≠0 := by
    intro z
    apply np
    rw [e];change σ 2*σ 0*σ 14*σ 13=0
    rw [z,mul_zero]
  have nt2 : σ 13/2≠0 := div_ne_zero nt (by norm_num)
  have rx := hx.inv ax
  rw [inv_div] at rx
  refine ⟨⟨mn,v.at₀.sq,v9,v11,v12,vr,v13⟩,
    ⟨np,v.nr,v.ns,nt2,nX,v.rr,sm,as_member v13,?_,as_member rx,?_⟩⟩
  · change ρ/(σ 13/2)∈O
    convert O.toSubring.mul_mem
      (O.toSubring.mul_mem (O.toSubring.mul_mem (st.mem 2) (st.mem 0)) (st.mem 14))
      (show (2:K)∈O from natCast_mem O.toSubring 2) using 1
    rw [div_eq_iff nt2,e]
    change σ 2*σ 0*σ 14*σ 13=_
    ring
  · have z := (transport v.nr h.a hx ax).div h.c ct
    change S/X∈O
    convert as_member z using 1
    apply (eq_div_iff (h.c.nonzero ct)).mpr
    rw [div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero nX (mul_ne_zero (pow_ne_zero _ np) v.ns))
      (mul_ne_zero (pow_ne_zero _ np) nX)).mpr
    ring

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
