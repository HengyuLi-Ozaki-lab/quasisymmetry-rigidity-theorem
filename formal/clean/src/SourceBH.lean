import OuterBH
import PowerBE
import RawSecBH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}
variable {x y u v : K}

structure Common (O : ValuationSubring K) (θ x y : K) : Prop where
  near : Near O θ x y
  unit : ∃ z, Reduces O x z ∧ Reduces O y z ∧ z ≠ 0

theorem Common.repeated {z : ResidueField O} (r : Reduces O x z) (e : y=x) (nz : z≠0) :
    Common O θ x y := by
  subst y
  exact ⟨Near.same (as_member r),z,r,r,nz⟩

theorem Common.mul (a : Common O θ x y) (b : Common O θ u v) : Common O θ (x*u) (y*v) := by
  obtain ⟨r,xr,yr,nr⟩ := a.unit
  obtain ⟨s,us,vs,ns⟩ := b.unit
  exact ⟨a.near.mul b.near,_,xr.mul us,yr.mul vs,mul_ne_zero nr ns⟩

theorem Common.pow (a : Common O θ x y) (n : ℕ) : Common O θ (x^n) (y^n) := by
  obtain ⟨r,xr,yr,nr⟩ := a.unit
  exact ⟨a.near.pow n,_,xr.pow n,yr.pow n,pow_ne_zero _ nr⟩

theorem Common.lit (O : ValuationSubring K) (θ : K) (co : ConstantsIn O)
    (n : ℕ) (h : n≠0) : Common O θ (n:K) (n:K) := by
  letI : CharZero (ResidueField O) := co.characteristic
  exact repeated (CubicI.num O n) rfl (Nat.cast_ne_zero.mpr h)

theorem Common.strip {s : K} (a : Common O θ u v) (h : Matched O θ s (u*x) (v*y)) :
    Matched O θ s x y := by
  obtain ⟨_,ru,rv,nz⟩ := a.unit
  exact h.unit a.near ru rv nz

theorem Common.byScale (a : Common O θ (u/ρ^2) (v/ρ^2))
    (h : Matched O θ (ρ^11) (u*x) (v*y)) : Matched O θ (ρ^9) x y := by
  apply a.strip
  constructor
  · unfold Tiny134
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div,div_div,←mul_assoc,mul_comm (ρ^2) θ,mul_assoc,←pow_add]
    exact h.diff
  · unfold Tiny134
    rw [div_mul_eq_mul_div,div_div,←pow_add]
    exact h.ref

structure Source (O : ValuationSubring K) (ρ θ : K) (σ τ : ℕ → K) : Prop extends Coupled O ρ θ σ τ where
  co : ConstantsIn O
  phg : Inputs O σ (θ*ρ^9)
  amp : Common O θ (σ 9/ρ^2) (τ 9/ρ^2)
  i : Common O θ (σ 0) (τ 0)
  a : Common O θ (σ 2) (τ 2)
  t : Common O θ (σ 14) (τ 14)

theorem Source.initial (s : Source O ρ θ σ τ) {P : Form65} {E : Form65}
    {n : ℕ} (h : Tiny134 O (σ 9*(θ*ρ^9)) (P.eval σ))
    (e : vanishes (.mul (.lit n) P) E=true) :
    Matched O θ (ρ^11) ((Form65.mul (.lit n) P).eval σ)
        ((Form65.mul (.lit n) P).eval τ) := by
  rw [s.toCoupled.zero e]
  refine ⟨?_,Tiny134.zero140 _ _⟩
  rw [sub_zero,mul_evalHW1j,lit_evalHW1j]
  have q := (h.num (n:ℤ)).mul s.amp.near.left
  unfold Tiny134 at q
  rw [div_mul_eq_mul_div,div_div] at q
  have e' : ρ^2*(σ 9*(θ*ρ^9))=σ 9*(θ*ρ^11) := by ring
  rw [e',mul_div_mul_left _ _ (show σ 9≠0 from by
    obtain ⟨z,r,_,nz⟩ := s.amp.unit
    intro err
    rw [err,zero_div] at r
    exact nz (r.unique (Reduces.zero O)))] at q
  exact q

theorem Source.response (s : Source O ρ θ σ τ) {P F : Form65} {q : CutBB.Tape}
    (test : ZeroBE.verify 9 11 1 P F q=true)
    (h : Matched O θ (ρ^11) (P.eval σ) (P.eval τ))
    (i : Common O θ (F.eval σ/ρ^2) (F.eval τ/ρ^2)) :
    Matched O θ (ρ^9) (q.exact.eval σ) (q.exact.eval τ) :=
  i.byScale ((s.toCoupled.outer test i.near).push h)

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
