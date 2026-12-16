import Assembly133
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


def Tiny134 (O : ValuationSubring K) (s x : K) := Reduces O (x/s) 0

variable {O : ValuationSubring K} {s t x y g z : K} {b : ResidueField O}

theorem Tiny134.add (p : Tiny134 O s x) (q : Tiny134 O s y) : Tiny134 O s (x+y) := by
  unfold Tiny134 at *
  rw [add_div]
  simpa only [zero_add] using p.add q

theorem Tiny134.sub (p : Tiny134 O s x) (q : Tiny134 O s y) : Tiny134 O s (x-y) := by
  unfold Tiny134 at *
  rw [sub_div]
  simpa only [sub_self] using p.sub q

theorem Tiny134.mul (p : Tiny134 O s x) (h : y ∈ O) : Tiny134 O s (y*x) := by
  unfold Tiny134 at *
  rw [mul_div_assoc]
  simpa only [mul_zero] using (Reduces.self (⟨_,h⟩ : O)).mul p

theorem Tiny134.cancel (p : Tiny134 O s (y*x)) (h : Reduces O y b) (nb : b ≠ 0) :
    Tiny134 O s x := by
  unfold Tiny134 at *
  rw [mul_div_assoc] at p
  have e := p.div h nb
  rwa [mul_div_cancel_left₀ _ (h.nonzero nb),zero_div] at e

theorem Tiny134.rate {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    {h : Ready u m} {η ρ : K} (p : Tiny134 O s x) (tan : Tangent69 h O η)
    (nd : b ≠ 0) (scale : Reduces O (η/ρ) b) (mx : x ∈ intrinsic h) :
    Tiny134 O s (ρ*δ x) := rate105 h tan nd scale mx p

theorem Tiny134.peel (p : Tiny134 O (g^3*s) (g^2*x)) (ng : g ≠ 0) :
    Tiny134 O (g*s) x := by
  unfold Tiny134 at *
  rwa [pow_succ g 2,mul_assoc,mul_div_mul_left _ _ (pow_ne_zero 2 ng)] at p

theorem Tiny134.relax (p : Tiny134 O (g^3*s) x) (hg : g ∈ O) (ng : g ≠ 0) :
    Tiny134 O (g*s) x :=
  (p.mul (O.pow_mem hg 2)).peel ng

theorem Tiny134.drop (p : Tiny134 O (g*s) x) (hg : g ∈ O) (ng : g ≠ 0) :
    Tiny134 O s x := by
  have q := p.mul hg
  unfold Tiny134 at *
  rwa [mul_div_mul_left _ _ ng] at q

theorem Tiny134.term {n : ℕ} (ng : g ≠ 0) (xs : x/s ∈ O)
    (sm : Reduces O y 0) (zr : z ∈ O) : Tiny134 O (g^n*s) (g^n*x*y*z) := by
  unfold Tiny134
  rw [mul_assoc (g^n),mul_assoc (g^n),mul_div_mul_left _ _ (pow_ne_zero _ ng),
    ← div_mul_eq_mul_div,← div_mul_eq_mul_div]
  simpa only [mul_zero,zero_mul] using
    ((Reduces.self (⟨_,xs⟩ : O)).mul sm).mul (Reduces.self (⟨_,zr⟩ : O))

end QSR.Integration.Ord.AxisField.Lower

