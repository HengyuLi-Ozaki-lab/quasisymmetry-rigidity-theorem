import FiveData

/-! Convert the full physical equations to the scaled body frame. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor
open QSR.Target QSR.LocalJet QSR.Physical

variable {ι ι' : Type*} {d : Params ℝ ι} {l : Fin 5 → ℝ}
  {p : AtPoint} {w : Params ℝ ι'} {t : Tape d l} {a : ℝ} {X Y Z : Jets}

structure Raw (t : Tape d l) (a : ℝ) (X Y Z : Jets) : Prop where
  field : conv scale t.U Z = conv scale t.W Y + jterm d X
  rad : conv dot (conv scale t.W Y + jterm d X) (radial X) = conv (· * ·) t.U t.R
  pair : Agree 5 (conv dot (conv scale t.W Y + jterm d X) Y)
    (conv (· * ·) t.U (strengthPair d))
  vol : conv dot Y (conv cross (dX X) (dY X)) = t.U
  rot : ∀ j, conv dot (dX Z) (dY X) 4 j - conv dot (dY Z) (dX X) 4 j = target4 d l a j

structure Full (p : AtPoint) (D : Data) (X Y Z : Jets) : Prop where
  field : ∀ n j, conv scale D.mass Z n j = num p D X Y n j
  rad : ∀ j, conv p.metric (num p D X Y) (radial X) 5 j = D.rad 5 j
  pair : ∀ j, conv p.metric (num p D X Y) Y 5 j = D.pair 5 j
  vol : ∀ j, conv dot Y (conv cross (dX X) (dY X)) 4 j = D.vol 4 j
  rot : ∀ j, curl 3 p X Z j = D.rot 4 j

theorem Raw.lifted (z : Scaled p d w)
    (h : Raw t a (p.lift (1/p.f) X) (p.lift 1 Y) (p.lift 1 Z)) :
    Full p (dataOf w p.ρ p.f p.δ t a) X Y Z := by
  let D := dataOf w p.ρ p.f p.δ t a
  have N : conv scale t.W (p.lift 1 Y) + jterm d (p.lift (1/p.f) X) =
      p.lift 1 (num p D X Y) := by
    unfold num
    rw [p.lift_add]
    have e := p.conv_scale 1 1 D.flux Y
    rw [one_mul,show p.weight 1 D.flux = t.W from restore p one_ne_zero t.W] at e
    rw [e,p.spin_lift d z.ruleA z.ruleB]
  have hm : p.weight 1 D.mass = t.U := restore p one_ne_zero _
  have f := one_div_ne_zero p.hf.ne'
  refine ⟨?_,?_,?_,?_,?_⟩
  · have e := h.field
    rw [N,← hm,p.conv_scale,one_mul] at e
    exact fun n j => p.cancel_vec (congrFun (congrFun e n) j)
  · have e := h.rad
    rw [N,p.radial_lift,p.conv_dot,← hm,← restore p f t.R,p.conv_weight,one_mul] at e
    exact fun j => p.cancel f (congrFun (congrFun e 5) j)
  · have e := h.pair
    rw [N,p.conv_dot,← hm,← z.pair_eq,p.conv_weight,one_mul] at e
    exact fun j => p.cancel one_ne_zero (e 5 le_rfl j)
  · have e := h.vol
    rw [p.DX,p.DY,p.conv_volume,p.det_factor,← hm] at e
    exact fun j => p.cancel one_ne_zero (congrFun (congrFun e 4) j)
  · intro j
    have e := h.rot j
    have e₁ : 1*(1/p.f*p.ρ) = p.δ := by rw [p.delta_rho]; ring
    have e₂ : 1*p.ρ*(1/p.f) = p.δ := by rw [p.delta_rho]; ring
    rw [p.DX,p.DX,p.DY,p.DY,p.conv_dot,p.conv_dot,e₁,e₂,← z.target_four] at e
    apply mul_left_cancel₀ (mul_ne_zero p.delta_ne (pow_ne_zero j p.ρ_ne))
    unfold curl
    rw [mul_sub]
    exact e

theorem Raw.normalized (z : Scaled p d w) (h : Raw t a X Y Z) :
    Full p (dataOf w p.ρ p.f p.δ t a) (p.lower p.f X) (p.lower 1 Y) (p.lower 1 Z) := by
  apply Raw.lifted z
  rw [p.lift_lower _ _ _ (one_div_mul_cancel p.hf.ne'),p.lift_lower _ _ _ (one_mul _),
    p.lift_lower _ _ _ (one_mul _)]
  exact h

theorem read_raw {Ω : Set V} {B u : Target.Field} {P₀ Ψ : Scalar}
    {c q e s : ℝ} {P C : ℝ → ℝ} {H : ι → Jets} {F : Physical.Z → V} {A : Axes} {i : ι}
    (ho : Domain Ω) (he : Equilibrium Ω B P₀) (hq : StrongQS Ω B P₀ Ψ u)
    (g : SectionData Ω B u P₀ Ψ d l H c q e P C i s A F)
    (fixed : Moving.Fixed B q F s) (pro : Profiles d c q e P C) :
    Raw (readTape g fixed) (newN3 d c q e P C)
      (vecCoeff (disp A F s)) (vecCoeff (Physical.vel A F s)) (vecCoeff (Physical.mag A B q F s)) := by
  refine ⟨g.fullField he hq fixed,g.fullRadialNum he hq fixed,?_,g.fullVolume he fixed,
    g.curlFour ho he hq pro⟩
  dsimp only [readTape]
  rw [g.fullPairNum he hq fixed]
  exact Agree.product _ (Agree.refl _ _) (g.pairFive ho he hq pro)

end QSR.Integration.Ord.Lead.Perm.Body.Step
