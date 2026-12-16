import Bound56
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

variable {F : Type} [Field F] {O : ValuationSubring F}
  {ε : F} {e ω : O} {σ : ℕ → F} {l n b t : ℕ}

theorem as_member {x : F} {v : ResidueField O} (h : Reduces O x v) : x ∈ O := by
  obtain ⟨a,rfl,_⟩ := h
  exact a.property

theorem inside_mem (he : ε ∈ O) (seed : Sized56 O ε e ω σ l n)
    {p : Raw} (ok : inside56 l n b t p = true) :
    ε^n * (e:F)^b * (ω:F)^t * p.meaning σ ∈ O := by
  induction p with
  | nil =>
    change _ * (0:F) ∈ _
    rw [mul_zero]
    exact O.zero_mem
  | node m u p ih =>
    obtain ⟨v,q⟩ := Bool.and_eq_true_iff.mp ok
    rw [Raw.mn,mul_add,mul_left_comm _ (u:F)]
    exact O.toSubring.add_mem (O.toSubring.mul_mem (show (u:F) ∈ O from by
      rw [← map_intCast O.subtype u]; exact (u:O).property)
      (bound_monomial he seed v)) (ih q)

theorem check_small [Algebra ℂ F] (lo : ConstantsIn O) (he : Reduces O ε 0)
    (seed : Sized56 O ε e ω σ l n) {u : ResidueField O}
    (unit : Reduces O (Pack.basis σ) u) (nu : u ≠ 0)
    {x : F} {p : Pack.Data} (val : Pack.Correct σ x p)
    (test : small56 l n b t p = true) :
    Reduces O (ε^(n+1) * (e:F)^b * (ω:F)^t * x) 0 := by
  letI : CharZero (ResidueField O) := lo.characteristic
  obtain ⟨ok,v⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨ns,_,eq⟩ := val ok
  have mem := inside_mem (as_member he) seed v
  have nat : Reduces O (p.s:F) (p.s:ResidueField O) := by
    simpa only [map_natCast] using lo.specialize (p.s:ℂ)
  have den := nat.mul (unit.pow p.d)
  have nz : (p.s:ResidueField O) * u^p.d ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr ns) (pow_ne_zero _ nu)
  let y : O := ⟨_,mem⟩
  have out := he.mul ((Reduces.self y).div den nz)
  rw [zero_mul] at out
  convert out using 1
  dsimp only [y]
  rw [eq,pow_succ]
  have q := den.nonzero nz
  rw [show ε^n * (e:F)^b * (ω:F)^t * (x * (p.s:F) * Pack.basis σ ^ p.d) =
      (ε^n * (e:F)^b * (ω:F)^t * x) * ((p.s:F) * Pack.basis σ ^ p.d) by ring,
      mul_div_cancel_right₀ _ q]
  ring

end QSR.Integration.Ord.AxisField.Fast
