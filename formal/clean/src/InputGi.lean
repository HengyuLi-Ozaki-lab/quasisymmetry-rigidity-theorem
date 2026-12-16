import CoordsGi
import LabelsGi

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGi
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 145000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
open FastGe
open FastGg (value value_term value_spec check axisX axisZ)
variable {w : ℂ} {r : Remaining}

noncomputable def scale (m : Mark Ω B Ψ) (w : ℂ) := (m.a:ℂ)^2/w^4
noncomputable def axisS (h : Ready u m) (w : ℂ) : K := c (scale m w)/k h^2
noncomputable def axisV (h : Ready u m) (w : ℂ) (j : ℕ) : K :=
  (c w)^2*δ^[j] (torque h)/(c m.a*(c w)^j)

noncomputable def env (h : Ready u m) (r : Remaining) (w : ℂ) (i : ℕ) :=
  if i=0 then c m.a else if i=1 then c (labC m r) else if i=2 then c w else
  if i=3 then axisS h w else if i=4 then c (r.m₂ 2) else if i=5 then c (r.m₂ 1) else
  if i=6 then c (r.f₃ 3) else if i=7 then c r.n₂ else
  if i=8 then axisZ h w else if i≤13 then axisX h w (i-9) else axisV h w (i-14)

theorem chart_basis (h : Ready u m) (r : Remaining) (g : w≠0) :
    basis (env h r w)≠0 :=
  mul_ne_zero ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)) ((map_ne_zero _).mpr g)

theorem chart_scale (h : Ready u m) (g : w≠0) :
    axisS h w*(c w)^4/(c m.a)^2=((k h)⁻¹)^2 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nw : c w≠0 := (map_ne_zero _).mpr g
  have na : c m.a≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  unfold axisS scale
  rw [show c ((m.a:ℂ)^2/w^4)=c m.a^2/(c w)^4 from by unfold c;rw [map_div₀,map_pow,map_pow]]
  field_simp;ring

theorem chart_x (h : Ready u m) (g : w≠0) (j : ℕ) :
    axisX h w j*(c w)^(j+1)=δ^[j] (X h) :=
  div_mul_cancel₀ _ (pow_ne_zero _ ((map_ne_zero _).mpr g))
theorem check_eq (h : Ready u m) (r : Remaining) (old new : Expr68)
    (τ υ : ℕ → Term55) (den : ℕ) (sc diff rem : Term55) (σ : ℕ → K)
    (nz : basis σ≠0)
    (bind : ∀ i, FastGg.value σ (τ i)=readW0q h r (coord i))
    (tiny : FastGg.value σ diff=0)
    (ck : FastGg.check old new τ υ den sc diff rem=true) :
    den*source h r old = FastGg.value σ sc * new.read (fun i=>FastGg.value σ (υ i)) := by
  have eq := zero_spec (value_spec σ nz
    (.sub (.sub (.mul (.lit den) (old.term τ)) (.mul sc (new.term υ))) (.mul diff rem))) nz ck
  have same : FastGg.value σ (old.term τ) = source h r old := by
    clear eq ck
    induction old with
    | atom i => exact bind i
    | lit i => rfl
    | add _ _ a b => exact congrArg₂ (·+·) a b
    | mul _ _ a b => exact congrArg₂ (·*·) a b
    | neg _ a => exact congrArg Neg.neg a
    | pow _ n a => exact congrArg (fun z=>z^n) a
  change den*FastGg.value σ (old.term τ)-FastGg.value σ sc*FastGg.value σ (new.term υ)-FastGg.value σ diff*FastGg.value σ rem=0 at eq
  rw [tiny,zero_mul,sub_zero,same,value_term] at eq
  exact sub_eq_zero.mp eq

end QSR.Integration.Ord.AxisField.Lower.FastGi
