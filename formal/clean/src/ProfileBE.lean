import EdgeProofBE
import EntryBB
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

structure Profile (O : ValuationSubring K) (σ : ℕ → K) (ρ R S : K)
    (α β γ ω θ δ : ResidueField O) : Prop where
  x : Reduces O (σ 10/(ρ*R)) α
  y : Reduces O (σ 11/(ρ^2*R)) β
  z : Reduces O (σ 12/(ρ^2*R)) γ
  a : Reduces O (σ 9*σ 14/(ρ^2*R)) ω
  c : Reduces O (σ 9*σ 14/(ρ^2*S)) θ
  d : Reduces O (R^2/S) δ
  first : α≠0 ∨ β≠0 ∨ γ≠0 ∨ ω≠0
  last : θ≠0 ∨ δ≠0

structure Equations {F : Type} [Field F] (α β γ ω θ δ : F) : Prop where
  g : 576*α+288*β+1728*γ=0
  b : 1536*ω+192*β=0
  c : 28366848*γ*θ-56733696*ω*θ-19035648*γ^3*δ=0
  k : 747159552*ω^2*θ-594542592*ω*γ*θ+110481408*γ^2*θ-114213888*γ^4*δ=0
  e : ω*δ=0

theorem Equations.solve {F : Type} [Field F] [CharZero F] {α β γ ω θ δ : F}
    (v : Equations α β γ ω θ δ) (f : α≠0 ∨ β≠0 ∨ γ≠0 ∨ ω≠0) (l : θ≠0 ∨ δ≠0) :
    α≠0 ∧ θ≠0 ∧ β/α=4 ∧ 4*γ/α= -4 ∧ 4*ω/α= -2 := by
  have ny : β= -8*ω := by linear_combination v.b/192
  have nx : α=4*ω-3*γ := by linear_combination v.g/576-v.b/384
  have na : ω≠0 := by
    intro e
    have nz : γ≠0 := by
      intro z
      simp [nx,ny,e,z] at f
    have c := v.c
    have k := v.k
    rw [e] at c k
    have ht : θ=0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 nz)
      linear_combination (6*γ*c-k)/59719680
    have hd : δ=0 := by
      apply mul_left_cancel₀ (pow_ne_zero 3 nz)
      rw [ht] at c
      linear_combination -c/19035648
    exact (l.elim (fun h => h ht) (fun h => h hd))
  have hd := (mul_eq_zero.mp v.e).resolve_left na
  have ht := l.resolve_right (not_ne_iff.mpr hd)
  have hz : γ=2*ω := by
    apply mul_right_cancel₀ ht
    have c := v.c
    rw [hd] at c
    linear_combination c/28366848
  have hx : α= -2*ω := by rw [nx,hz];ring
  have nn : α≠0 := hx.symm ▸ mul_ne_zero (by norm_num) na
  refine ⟨nn,ht,(div_eq_iff nn).mpr ?_,(div_eq_iff nn).mpr ?_,(div_eq_iff nn).mpr ?_⟩
  all_goals simp only [hx,ny,hz];ring

theorem core_square (q : σ 0^2= -1) (e : ρ=coreBB σ) :
    ρ^2= -(σ 2^2*σ 13^2*σ 14^2) := by
  rw [e]
  change (σ 2*σ 0*σ 14*σ 13)^2=_
  rw [mul_pow,mul_pow,mul_pow,q];ring

theorem readFrontG (f : BoundsFront O σ ρ R S)
    (h : Profile O σ ρ R S α β γ ω θ δ)
    (q : σ 0^2= -1) (e : ρ=coreBB σ) (np : ρ≠0) (nr : R≠0) (ns : S≠0) :
    576*α+288*β+1728*γ=0 := by
  have key : frontG.eval σ=576*ρ*σ 10+288*σ 11+1728*σ 12 := by
    simp only [frontG,mul_evalHW1j,add_evalHW1j,lit_evalHW1j,atom_evalHW1j,
      powHW1j_eval,Int.cast_neg,Int.cast_ofNat]
    rw [e];change _=576*(σ 2*σ 0*σ 14*σ 13)*σ 10+288*σ 11+1728*σ 12
    ring
  have t := f.rg
  unfold Tiny134 at t
  rw [key] at t
  have z := (((CubicI.num O 576).mul h.x).add ((CubicI.num O 288).mul h.y)).add ((CubicI.num O 1728).mul h.z)
  norm_num only [Nat.cast_ofNat] at z
  refine Reduces.unique ?_ t
  convert z using 1
  rw [add_div,add_div]
  simp only [div_pow,←mul_div_assoc,div_mul_div_comm,div_mul_eq_mul_div,div_div]
  repeat' first | apply congrArg₂ (·+·) | apply congrArg₂ (·-·)
  all_goals
    first
    | (apply (div_eq_div_iff (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)
        (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)).mpr
       ring)
    | (field_simp <;> ring)

theorem readFrontB (f : BoundsFront O σ ρ R S)
    (h : Profile O σ ρ R S α β γ ω θ δ)
    (q : σ 0^2= -1) (e : ρ=coreBB σ) (np : ρ≠0) (nr : R≠0) (ns : S≠0) :
    1536*ω+192*β=0 := by
  have key : frontB.eval σ=ρ^2*(1536*(σ 9*σ 14)+192*σ 11) := by
    simp only [frontB,mul_evalHW1j,add_evalHW1j,lit_evalHW1j,atom_evalHW1j,
      powHW1j_eval,Int.cast_neg,Int.cast_ofNat]
    rw [core_square q e]
    ring
  have t := f.rb
  unfold Tiny134 at t
  rw [key] at t
  have z := ((CubicI.num O 1536).mul h.a).add ((CubicI.num O 192).mul h.y)
  norm_num only [Nat.cast_ofNat] at z
  refine Reduces.unique ?_ t
  convert z using 1
  rw [mul_add,add_div]
  simp only [div_pow,←mul_div_assoc,div_mul_div_comm,div_mul_eq_mul_div,div_div]
  repeat' first | apply congrArg₂ (·+·) | apply congrArg₂ (·-·)
  all_goals
    first
    | (apply (div_eq_div_iff (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)
        (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)).mpr
       ring)
    | (field_simp <;> ring)

theorem readFrontC (f : BoundsFront O σ ρ R S)
    (h : Profile O σ ρ R S α β γ ω θ δ)
    (q : σ 0^2= -1) (e : ρ=coreBB σ) (np : ρ≠0) (nr : R≠0) (ns : S≠0) :
    28366848*γ*θ-56733696*ω*θ-19035648*γ^3*δ=0 := by
  have key : frontC.eval σ=ρ^2*(ρ^2*(σ 9*σ 14)*(28366848*σ 12-56733696*(σ 9*σ 14))-19035648*σ 12^3) := by
    simp only [frontC,mul_evalHW1j,add_evalHW1j,lit_evalHW1j,atom_evalHW1j,
      powHW1j_eval,Int.cast_neg,Int.cast_ofNat]
    rw [core_square q e]
    ring
  have t := f.rc
  unfold Tiny134 at t
  rw [key] at t
  have z := ((((CubicI.num O 28366848).mul h.z).mul h.c).sub (((CubicI.num O 56733696).mul h.a).mul h.c)).sub (((CubicI.num O 19035648).mul (h.z.pow 3)).mul h.d)
  norm_num only [Nat.cast_ofNat] at z
  refine Reduces.unique ?_ t
  convert z using 1
  rw [mul_sub,mul_sub (ρ^2*(σ 9*σ 14)),mul_sub,sub_div,sub_div]
  simp only [div_pow,←mul_div_assoc,div_mul_div_comm,div_mul_eq_mul_div,div_div]
  repeat' first | apply congrArg₂ (·+·) | apply congrArg₂ (·-·)
  all_goals
    first
    | (apply (div_eq_div_iff (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)
        (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)).mpr
       ring)
    | (field_simp <;> ring)

theorem readFrontK (f : BoundsFront O σ ρ R S)
    (h : Profile O σ ρ R S α β γ ω θ δ)
    (q : σ 0^2= -1) (e : ρ=coreBB σ) (np : ρ≠0) (nr : R≠0) (ns : S≠0) :
    747159552*ω^2*θ-594542592*ω*γ*θ+110481408*γ^2*θ-114213888*γ^4*δ=0 := by
  have key : frontK.eval σ=ρ^2*(ρ^2*(σ 9*σ 14)*(747159552*(σ 9*σ 14)^2-594542592*(σ 9*σ 14)*σ 12+110481408*σ 12^2)-114213888*σ 12^4) := by
    simp only [frontK,mul_evalHW1j,add_evalHW1j,lit_evalHW1j,atom_evalHW1j,
      powHW1j_eval,Int.cast_neg,Int.cast_ofNat]
    rw [core_square q e]
    ring
  have t := f.rk
  unfold Tiny134 at t
  rw [key] at t
  have z := (((((CubicI.num O 747159552).mul (h.a.pow 2)).mul h.c).sub ((((CubicI.num O 594542592).mul h.a).mul h.z).mul h.c)).add (((CubicI.num O 110481408).mul (h.z.pow 2)).mul h.c)).sub (((CubicI.num O 114213888).mul (h.z.pow 4)).mul h.d)
  norm_num only [Nat.cast_ofNat] at z
  refine Reduces.unique ?_ t
  convert z using 1
  rw [mul_sub,mul_add (ρ^2*(σ 9*σ 14)),mul_sub (ρ^2*(σ 9*σ 14)),mul_add,mul_sub,sub_div,add_div,sub_div]
  simp only [div_pow,←mul_div_assoc,div_mul_div_comm,div_mul_eq_mul_div,div_div]
  repeat' first | apply congrArg₂ (·+·) | apply congrArg₂ (·-·)
  all_goals
    first
    | (apply (div_eq_div_iff (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)
        (by repeat' first | assumption | apply mul_ne_zero | apply pow_ne_zero)).mpr
       ring)
    | (field_simp <;> ring)

theorem Profile.equations (h : Profile O σ ρ R S α β γ ω θ δ) (v : Bound O σ ρ R S)
    (f : BoundsFront O σ ρ R S) (sr : Reduces O R 0) (e : ρ=coreBB σ) :
    Equations α β γ ω θ δ := by
  have q := v.at₀.sq
  have n := v.at₀.nr
  refine ⟨readFrontG f h q e n v.nr v.ns,readFrontB f h q e n v.nr v.ns,
    readFrontC f h q e n v.nr v.ns,readFrontK f h q e n v.nr v.ns,?_⟩
  have r := h.c.mul sr
  rw [mul_zero] at r
  apply (h.a.mul h.d).unique
  convert r using 1
  have nr := v.nr
  have ns := v.ns
  field_simp <;> ring

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
