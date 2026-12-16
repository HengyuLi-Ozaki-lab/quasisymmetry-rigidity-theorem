import WeightOps29

/-! Generated with python3 -B MakeBound29.py. The first evaluation sets
both accelerations to zero. The second uses ordinary products only when
at most one factor lies outside the first-jet field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Lead
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 2500000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (c : Coeff)

private theorem weight_real_g :
    Tracks (L h 1) (fun s => g c (low m s)) :=
  (Tracks.sub (Tracks.div (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne'))) (Tracks.mul (Tracks.pow ((affine_first h).1) 2) (Tracks.add (Tracks.add (Tracks.const (L h 1) (c.b)) (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).2.1) 2))) ((affine_first h).2.2.2))))

private theorem weight_real_tau :
    Tracks (L h 1) (fun s => tau c (low m s)) :=
  (Tracks.sub (Tracks.div (Tracks.add (weight_real_g h c) (Tracks.const (L h 1) (c.l))) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num))) (Tracks.div (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne'))))

private theorem weight_real_V₀ :
    Tracks (L h 1) (fun s => V₀ c (low m s)) :=
  (Tracks.add (Tracks.add (Tracks.mul ((affine_first h).2.2.1) ((affine_first h).2.1)) (Tracks.mul ((affine_first h).1) ((affine_first h).2.2.2))) (Tracks.div (weight_real_tau h c) ((affine_first h).1) (fun s => (Pivot.positive h s).ne')))

private theorem weight_real_xr :
    Tracks (L h 1) (fun s => xr c (low m s)) :=
  (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) (Tracks.add (Tracks.mul (Tracks.const (L h 1) (2)) (weight_real_V₀ h c)) (Tracks.mul (Tracks.const (L h 1) (c.b)) ((affine_first h).1)))) (Tracks.div (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.neg (Tracks.const (L h 1) (2))) (weight_real_tau h c)) ((affine_first h).1)) (Tracks.div (Tracks.const (L h 1) (c.a)) ((affine_first h).1) (fun s => (Pivot.positive h s).ne'))) ((affine_first h).1) (fun s => (Pivot.positive h s).ne'))) (Tracks.mul (Tracks.mul ((affine_first h).1) ((affine_first h).2.1)) (Tracks.sub (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).1)) ((affine_first h).2.1))))) (Tracks.const (L h 1) (c.K)))

private theorem weight_real_U₀ :
    Tracks (L h 1) (fun s => U₀ c (low m s)) :=
  (Tracks.sub (Tracks.div (Tracks.neg ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne'))) (Tracks.mul (Tracks.mul (weight_real_tau h c) ((affine_first h).1)) ((affine_first h).2.1)))

private theorem weight_real_V₁ :
    Tracks (L h 1) (fun s => V₁ c (low m s)) :=
  (Tracks.add (weight_real_V₀ h c) (Tracks.mul (Tracks.const (L h 1) (c.b)) ((affine_first h).1)))

private theorem weight_real_dt₀ (v : Fiber δ (inc (curvature h)) (inc (shear h))) (der : ∀ x ∈ L h 1, v.W 1 (δ x)) :
    WeightTrack v (fun s => dt₀ c (low m s)) :=
  (WeightTrack.add (WeightTrack.sub (WeightTrack.sub (WeightTrack.of_base v (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.neg (Tracks.const (L h 1) (c.b))) ((affine_first h).2.2.1)) ((affine_first h).2.1)) ((affine_first h).1)) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.b)) ((affine_first h).2.2.2)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.mul (Tracks.pow ((affine_first h).2.2.1) 2) (Tracks.pow ((affine_first h).2.1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.mul (Tracks.const (L h 1) (3)) (Tracks.pow ((affine_first h).2.2.1) 2)) (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.pow ((affine_first h).1) 4)) (fun s => (mul_ne_zero (by norm_num) (pow_ne_zero 4 (Pivot.positive h s).ne'))))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) ((affine_first h).2.2.2)) ((affine_first h).2.1)) ((affine_first h).1))) (Tracks.div (Tracks.mul (Tracks.pow ((affine_first h).2.2.2) 2) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num))))) (WeightTrack.div (WeightTrack.mul (WeightTrack.mul ((weight_second h v der).2) ((affine_first h).2.1)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (WeightTrack.div (WeightTrack.mul (WeightTrack.mul ((weight_second h v der).1) (Tracks.pow ((affine_first h).2.1) 2)) ((affine_first h).1)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (WeightTrack.div ((weight_second h v der).1) (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.pow ((affine_first h).1) 3)) (fun s => (mul_ne_zero (by norm_num) (pow_ne_zero 3 (Pivot.positive h s).ne')))))

private theorem weight_real_t₁ :
    Tracks (L h 1) (fun s => t₁ c (low m s)) :=
  (Tracks.div (Tracks.sub (Tracks.add (Tracks.mul (Tracks.sub (Tracks.sub (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).2.1) 2)) (Tracks.const (L h 1) (c.b))) ((affine_first h).2.2.2)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.div (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne')))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) ((affine_first h).2.1)) ((affine_first h).1))) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))

private theorem weight_real_u₀ (v : Fiber δ (inc (curvature h)) (inc (shear h))) (der : ∀ x ∈ L h 1, v.W 1 (δ x)) :
    WeightTrack v (fun s => u₀ c (low m s)) :=
  (WeightTrack.div (WeightTrack.add (WeightTrack.of_base v (Tracks.add (Tracks.const (L h 1) (c.p 0)) (Tracks.add (Tracks.add (Tracks.neg (Tracks.const (L h 1) (1))) (Tracks.pow (weight_real_U₀ h c) 2)) (Tracks.mul (weight_real_V₁ h c) (weight_real_V₀ h c))))) (WeightTrack.add (WeightTrack.left (Tracks.const (L h 1) (2)) (weight_real_dt₀ h c v der)) (WeightTrack.of_base v (Tracks.mul (Tracks.const (L h 1) (c.b)) (weight_real_t₁ h c))))) (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) (fun s => (mul_ne_zero (by norm_num) (Pivot.positive h s).ne')))

private theorem weight_real_W₀ :
    Tracks (L h 1) (fun s => W₀ c (low m s)) :=
  (Tracks.mul (Tracks.neg (weight_real_tau h c)) ((affine_first h).1))

private theorem weight_real_W₁ :
    Tracks (L h 1) (fun s => W₁ c (low m s)) :=
  (Tracks.sub (weight_real_W₀ h c) (Tracks.div (Tracks.const (L h 1) (c.a)) ((affine_first h).1) (fun s => (Pivot.positive h s).ne')))

private theorem weight_real_Z₁ :
    Tracks (L h 1) (fun s => Z₁ c (low m s)) :=
  (Tracks.sub ((affine_first h).2.2.1) (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.mul ((affine_first h).1) ((affine_first h).2.1))))

private theorem weight_real_dt₁ (v : Fiber δ (inc (curvature h)) (inc (shear h))) (der : ∀ x ∈ L h 1, v.W 1 (δ x)) :
    WeightTrack v (fun s => dt₁ c (low m s)) :=
  (WeightTrack.sub (WeightTrack.sub (WeightTrack.of_base v (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.add (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).2.1) 2)) ((affine_first h).1)) (Tracks.div (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne')))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.2)) ((affine_first h).2.1)) (Tracks.pow ((affine_first h).1) 2))) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.b)) ((affine_first h).2.2.1)) ((affine_first h).1))) (Tracks.mul (Tracks.pow ((affine_first h).2.2.1) 2) ((affine_first h).2.1))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) ((affine_first h).2.2.2)) ((affine_first h).1)))) (WeightTrack.div (WeightTrack.mul ((weight_second h v der).2) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (WeightTrack.mul (WeightTrack.mul ((weight_second h v der).1) ((affine_first h).2.1)) ((affine_first h).1)))

private theorem weight_real_t₂ :
    Tracks (L h 1) (fun s => t₂ c (low m s)) :=
  (Tracks.div (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.1)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.mul ((affine_first h).2.2.1) ((affine_first h).1))) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))

private theorem weight_real_t₀ :
    Tracks (L h 1) (fun s => t₀ c (low m s)) :=
  (Tracks.div (Tracks.neg (Tracks.sub (Tracks.add (Tracks.mul (Tracks.mul (Tracks.add (Tracks.const (L h 1) (c.b)) ((affine_first h).2.2.2)) ((affine_first h).2.1)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.mul (Tracks.mul ((affine_first h).2.2.1) (Tracks.pow ((affine_first h).2.1) 2)) ((affine_first h).1))) (Tracks.div ((affine_first h).2.2.1) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne'))))) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))

private theorem weight_real_u₁ (v : Fiber δ (inc (curvature h)) (inc (shear h))) (der : ∀ x ∈ L h 1, v.W 1 (δ x)) :
    WeightTrack v (fun s => u₁ c (low m s)) :=
  (WeightTrack.div (WeightTrack.add (WeightTrack.of_base v (Tracks.add (Tracks.const (L h 1) (c.p 1)) (Tracks.add (Tracks.add (Tracks.add (Tracks.mul (weight_real_U₀ h c) (weight_real_W₀ h c)) (Tracks.mul (weight_real_V₁ h c) ((affine_first h).2.2.1))) (Tracks.mul (weight_real_W₁ h c) (weight_real_U₀ h c))) (Tracks.mul (weight_real_Z₁ h c) (weight_real_V₀ h c))))) (WeightTrack.add (WeightTrack.left (Tracks.const (L h 1) (2)) (weight_real_dt₁ h c v der)) (WeightTrack.of_base v (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.b)) (Tracks.const (L h 1) (2))) (weight_real_t₂ h c)) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.const (L h 1) (2))) (weight_real_t₀ h c)))))) (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) (fun s => (mul_ne_zero (by norm_num) (Pivot.positive h s).ne')))

private theorem weight_real_v₀ (v : Fiber δ (inc (curvature h)) (inc (shear h))) (der : ∀ x ∈ L h 1, v.W 1 (δ x)) :
    WeightTrack v (fun s => v₀ c (low m s)) :=
  (WeightTrack.left (Tracks.neg (Tracks.pow ((affine_first h).1) 2)) (WeightTrack.sub (WeightTrack.left (Tracks.const (L h 1) (2)) (weight_real_u₀ h c v der)) (WeightTrack.left ((affine_first h).2.1) (weight_real_u₁ h c v der))))

private theorem weight_real_dt₂ (v : Fiber δ (inc (curvature h)) (inc (shear h))) (der : ∀ x ∈ L h 1, v.W 1 (δ x)) :
    WeightTrack v (fun s => dt₂ c (low m s)) :=
  (WeightTrack.sub (WeightTrack.of_base v (Tracks.sub (Tracks.add (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.1)) ((affine_first h).2.1)) ((affine_first h).1)) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.2)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.pow ((affine_first h).2.2.1) 2) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num))))) (WeightTrack.div (WeightTrack.mul ((weight_second h v der).1) ((affine_first h).1)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num))))

private theorem weight_real_u₂ (v : Fiber δ (inc (curvature h)) (inc (shear h))) (der : ∀ x ∈ L h 1, v.W 1 (δ x)) :
    WeightTrack v (fun s => u₂ c (low m s)) :=
  (WeightTrack.div (WeightTrack.add (WeightTrack.of_base v (Tracks.add (Tracks.const (L h 1) (c.p 2)) (Tracks.add (Tracks.mul (weight_real_W₁ h c) (weight_real_W₀ h c)) (Tracks.mul (weight_real_Z₁ h c) ((affine_first h).2.2.1))))) (WeightTrack.sub (WeightTrack.left (Tracks.const (L h 1) (2)) (weight_real_dt₂ h c v der)) (WeightTrack.of_base v (Tracks.mul (Tracks.const (L h 1) (c.a)) (weight_real_t₁ h c))))) (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) (fun s => (mul_ne_zero (by norm_num) (Pivot.positive h s).ne')))

private theorem weight_real_v₁ (v : Fiber δ (inc (curvature h)) (inc (shear h))) (der : ∀ x ∈ L h 1, v.W 1 (δ x)) :
    WeightTrack v (fun s => v₁ c (low m s)) :=
  (WeightTrack.div (WeightTrack.left (Tracks.neg (Tracks.pow ((affine_first h).1) 2)) (WeightTrack.sub (weight_real_u₁ h c v der) (WeightTrack.left (Tracks.mul ((affine_first h).2.1) (Tracks.const (L h 1) (2))) (weight_real_u₂ h c v der)))) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))

private theorem weight_real_x₀ (v : Fiber δ (inc (curvature h)) (inc (shear h))) (der : ∀ x ∈ L h 1, v.W 1 (δ x)) :
    WeightTrack v (fun s => x₀ c (low m s)) :=
  (WeightTrack.add (WeightTrack.sub (WeightTrack.sub (WeightTrack.sub (WeightTrack.add (WeightTrack.left (Tracks.const (L h 1) (2)) (WeightTrack.sub (WeightTrack.left ((affine_first h).1) (WeightTrack.add (WeightTrack.left (weight_real_tau h c) (weight_real_u₀ h c v der)) (WeightTrack.left (Tracks.const (L h 1) (c.b)) (weight_real_v₀ h c v der)))) (WeightTrack.left (weight_real_W₁ h c) (weight_real_u₀ h c v der)))) (WeightTrack.add (WeightTrack.add (WeightTrack.of_base v (weight_real_t₁ h c)) (WeightTrack.left (weight_real_U₀ h c) (weight_real_u₁ h c v der))) (WeightTrack.left (weight_real_V₁ h c) (weight_real_v₀ h c v der)))) (WeightTrack.div (WeightTrack.sub (WeightTrack.add (WeightTrack.sub (WeightTrack.of_base v (Tracks.mul ((affine_first h).1) (weight_real_t₁ h c))) (WeightTrack.left (weight_real_tau h c) (weight_real_v₀ h c v der))) (WeightTrack.left (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.b))) (weight_real_u₂ h c v der))) (WeightTrack.left (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) (weight_real_u₀ h c v der))) ((affine_first h).1) (fun s => (Pivot.positive h s).ne'))) (WeightTrack.left (Tracks.mul ((affine_first h).1) ((affine_first h).2.1)) (WeightTrack.add (WeightTrack.left (weight_real_tau h c) (weight_real_u₁ h c v der)) (WeightTrack.left (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.b))) (weight_real_v₁ h c v der))))) (WeightTrack.left (Tracks.div ((affine_first h).2.2.1) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne'))) (weight_real_u₁ h c v der))) (WeightTrack.left (Tracks.add (Tracks.mul ((affine_first h).2.2.1) ((affine_first h).2.1)) (Tracks.mul ((affine_first h).1) ((affine_first h).2.2.2))) (weight_real_v₀ h c v der)))

private theorem weight_real_dg (v : Fiber δ (inc (curvature h)) (inc (shear h))) (der : ∀ x ∈ L h 1, v.W 1 (δ x)) :
    WeightTrack v (fun s => dg c (low m s)) :=
  (WeightTrack.sub (WeightTrack.of_base v (Tracks.sub (Tracks.div (Tracks.mul (Tracks.mul (Tracks.neg (Tracks.const (L h 1) (2))) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne'))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) ((affine_first h).2.2.1)) (Tracks.add (Tracks.add (Tracks.const (L h 1) (c.b)) (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).2.1) 2))) ((affine_first h).2.2.2))))) (WeightTrack.left (Tracks.pow ((affine_first h).1) 2) (WeightTrack.add (WeightTrack.of_base v (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.1)) ((affine_first h).2.2.2))) ((weight_second h v der).2))))

private theorem weight_real_dw (v : Fiber δ (inc (curvature h)) (inc (shear h))) (der : ∀ x ∈ L h 1, v.W 1 (δ x)) :
    WeightTrack v (fun s => dw c (low m s)) :=
  (WeightTrack.add (WeightTrack.sub (WeightTrack.add (WeightTrack.add (WeightTrack.left (Tracks.mul (Tracks.const (L h 1) (4)) (Tracks.sub (Tracks.div ((affine_first h).2.2.1) ((affine_first h).1) (fun s => (Pivot.positive h s).ne')) (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.1)))) (WeightTrack.sub (WeightTrack.sub (WeightTrack.div ((weight_second h v der).1) ((affine_first h).1) (fun s => (Pivot.positive h s).ne')) (WeightTrack.of_base v (Tracks.div (Tracks.pow ((affine_first h).2.2.1) 2) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne'))))) (WeightTrack.of_base v (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.2))))) (WeightTrack.left (weight_real_g h c) (weight_real_dg h c v der))) (WeightTrack.of_base v (Tracks.mul (Tracks.div (Tracks.const (L h 1) (c.l)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num))) (Tracks.sub (Tracks.add (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) ((affine_first h).2.2.1)) (Tracks.add (Tracks.const (L h 1) (c.b)) (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).2.1) 2)))) (Tracks.mul (Tracks.pow ((affine_first h).1) 2) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.1)) ((affine_first h).2.2.2)))) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne'))))))) (WeightTrack.of_base v (Tracks.add (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) ((affine_first h).2.2.1)) (Tracks.sub (Tracks.add (Tracks.sub (Tracks.const (L h 1) (c.p 0)) (Tracks.mul ((affine_first h).2.1) (Tracks.const (L h 1) (c.p 1)))) (Tracks.mul (Tracks.pow ((affine_first h).2.1) 2) (Tracks.const (L h 1) (c.p 2)))) (Tracks.const (L h 1) (1)))) (Tracks.mul (Tracks.pow ((affine_first h).1) 2) (Tracks.add (Tracks.mul (Tracks.neg ((affine_first h).2.2.2)) (Tracks.const (L h 1) (c.p 1))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.1)) ((affine_first h).2.2.2)) (Tracks.const (L h 1) (c.p 2)))))))) (WeightTrack.of_base v (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.p 2))) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne')))))

private theorem weight_real_M (v : Fiber δ (inc (curvature h)) (inc (shear h))) (der : ∀ x ∈ L h 1, v.W 1 (δ x)) :
    WeightTrack v (fun s => M c (low m s)) :=
  (WeightTrack.add (WeightTrack.add (WeightTrack.of_base v (Tracks.mul ((affine_first h).1) (Tracks.sub (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).1)) ((affine_first h).2.1))))) (WeightTrack.add (WeightTrack.sub (WeightTrack.left ((affine_first h).1) (WeightTrack.add (WeightTrack.left (weight_real_tau h c) (weight_real_u₁ h c v der)) (WeightTrack.left (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.b))) (weight_real_v₁ h c v der)))) (WeightTrack.add (WeightTrack.left (weight_real_W₁ h c) (weight_real_u₁ h c v der)) (WeightTrack.left (weight_real_Z₁ h c) (weight_real_v₀ h c v der)))) (WeightTrack.left (Tracks.const (L h 1) (2)) (WeightTrack.sub (WeightTrack.sub (WeightTrack.add (WeightTrack.add (WeightTrack.of_base v (weight_real_t₂ h c)) (WeightTrack.left (weight_real_U₀ h c) (weight_real_u₂ h c v der))) (WeightTrack.left (weight_real_V₁ h c) (weight_real_v₁ h c v der))) (WeightTrack.div (WeightTrack.sub (WeightTrack.sub (WeightTrack.of_base v (Tracks.mul ((affine_first h).1) (weight_real_t₂ h c))) (WeightTrack.left (weight_real_tau h c) (weight_real_v₁ h c v der))) (WeightTrack.left (Tracks.const (L h 1) (c.a)) (weight_real_u₁ h c v der))) ((affine_first h).1) (fun s => (Pivot.positive h s).ne'))) (WeightTrack.left (Tracks.mul ((affine_first h).1) ((affine_first h).2.1)) (WeightTrack.sub (WeightTrack.left (weight_real_tau h c) (weight_real_u₂ h c v der)) (WeightTrack.left (Tracks.const (L h 1) (c.a)) (weight_real_v₀ h c v der)))))))) (WeightTrack.add (WeightTrack.sub (WeightTrack.sub (weight_real_dw h c v der) (WeightTrack.left ((affine_first h).2.2.1) (weight_real_v₀ h c v der))) (WeightTrack.left (Tracks.div (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne'))) (weight_real_u₂ h c v der))) (WeightTrack.left (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.add (Tracks.mul ((affine_first h).2.2.1) ((affine_first h).2.1)) (Tracks.mul ((affine_first h).1) ((affine_first h).2.2.2)))) (weight_real_v₁ h c v der))))

private theorem weight_real_remainder (ha : c.a ≠ 0) (v : Fiber δ (inc (curvature h)) (inc (shear h))) (der : ∀ x ∈ L h 1, v.W 1 (δ x)) :
    WeightTrack v (fun s => remainder c (low m s)) :=
  (WeightTrack.add (WeightTrack.add (WeightTrack.of_base v (weight_real_xr h c)) (weight_real_x₀ h c v der)) (WeightTrack.div (WeightTrack.left (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.1)) (Tracks.div (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) ((affine_first h).1) (fun s => (Pivot.positive h s).ne'))) (weight_real_M h c v der)) (Tracks.const (L h 1) (c.a)) (fun _ => ha)))

private theorem weight_zero_dt₁ :
    Tracks (L h 1) (fun s => dt₁ c (Lead.zero (low m s))) :=
  (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.add (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).2.1) 2)) ((affine_first h).1)) (Tracks.div (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne')))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.2)) ((affine_first h).2.1)) (Tracks.pow ((affine_first h).1) 2))) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.b)) ((affine_first h).2.2.1)) ((affine_first h).1))) (Tracks.mul (Tracks.pow ((affine_first h).2.2.1) 2) ((affine_first h).2.1))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) ((affine_first h).2.2.2)) ((affine_first h).1))) (Tracks.div (Tracks.mul (Tracks.const (L h 1) 0) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) 0) ((affine_first h).2.1)) ((affine_first h).1)))

private theorem weight_zero_u₁ :
    Tracks (L h 1) (fun s => u₁ c (Lead.zero (low m s))) :=
  (Tracks.div (Tracks.add (Tracks.add (Tracks.const (L h 1) (c.p 1)) (Tracks.add (Tracks.add (Tracks.add (Tracks.mul (weight_real_U₀ h c) (weight_real_W₀ h c)) (Tracks.mul (weight_real_V₁ h c) ((affine_first h).2.2.1))) (Tracks.mul (weight_real_W₁ h c) (weight_real_U₀ h c))) (Tracks.mul (weight_real_Z₁ h c) (weight_real_V₀ h c)))) (Tracks.add (Tracks.mul (Tracks.const (L h 1) (2)) (weight_zero_dt₁ h c)) (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.b)) (Tracks.const (L h 1) (2))) (weight_real_t₂ h c)) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.const (L h 1) (2))) (weight_real_t₀ h c))))) (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) (fun s => (mul_ne_zero (by norm_num) (Pivot.positive h s).ne')))

private theorem weight_zero_dt₂ :
    Tracks (L h 1) (fun s => dt₂ c (Lead.zero (low m s))) :=
  (Tracks.sub (Tracks.sub (Tracks.add (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.1)) ((affine_first h).2.1)) ((affine_first h).1)) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.2)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.pow ((affine_first h).2.2.1) 2) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.mul (Tracks.const (L h 1) 0) ((affine_first h).1)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num))))

private theorem weight_zero_u₂ :
    Tracks (L h 1) (fun s => u₂ c (Lead.zero (low m s))) :=
  (Tracks.div (Tracks.add (Tracks.add (Tracks.const (L h 1) (c.p 2)) (Tracks.add (Tracks.mul (weight_real_W₁ h c) (weight_real_W₀ h c)) (Tracks.mul (weight_real_Z₁ h c) ((affine_first h).2.2.1)))) (Tracks.sub (Tracks.mul (Tracks.const (L h 1) (2)) (weight_zero_dt₂ h c)) (Tracks.mul (Tracks.const (L h 1) (c.a)) (weight_real_t₁ h c)))) (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) (fun s => (mul_ne_zero (by norm_num) (Pivot.positive h s).ne')))

private theorem weight_zero_v₁ :
    Tracks (L h 1) (fun s => v₁ c (Lead.zero (low m s))) :=
  (Tracks.div (Tracks.mul (Tracks.neg (Tracks.pow ((affine_first h).1) 2)) (Tracks.sub (weight_zero_u₁ h c) (Tracks.mul (Tracks.mul ((affine_first h).2.1) (Tracks.const (L h 1) (2))) (weight_zero_u₂ h c)))) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))

private theorem weight_zero_dt₀ :
    Tracks (L h 1) (fun s => dt₀ c (Lead.zero (low m s))) :=
  (Tracks.add (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.neg (Tracks.const (L h 1) (c.b))) ((affine_first h).2.2.1)) ((affine_first h).2.1)) ((affine_first h).1)) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.b)) ((affine_first h).2.2.2)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.mul (Tracks.pow ((affine_first h).2.2.1) 2) (Tracks.pow ((affine_first h).2.1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.mul (Tracks.const (L h 1) (3)) (Tracks.pow ((affine_first h).2.2.1) 2)) (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.pow ((affine_first h).1) 4)) (fun s => (mul_ne_zero (by norm_num) (pow_ne_zero 4 (Pivot.positive h s).ne'))))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) ((affine_first h).2.2.2)) ((affine_first h).2.1)) ((affine_first h).1))) (Tracks.div (Tracks.mul (Tracks.pow ((affine_first h).2.2.2) 2) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) 0) ((affine_first h).2.1)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) 0) (Tracks.pow ((affine_first h).2.1) 2)) ((affine_first h).1)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.const (L h 1) 0) (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.pow ((affine_first h).1) 3)) (fun s => (mul_ne_zero (by norm_num) (pow_ne_zero 3 (Pivot.positive h s).ne')))))

private theorem weight_zero_u₀ :
    Tracks (L h 1) (fun s => u₀ c (Lead.zero (low m s))) :=
  (Tracks.div (Tracks.add (Tracks.add (Tracks.const (L h 1) (c.p 0)) (Tracks.add (Tracks.add (Tracks.neg (Tracks.const (L h 1) (1))) (Tracks.pow (weight_real_U₀ h c) 2)) (Tracks.mul (weight_real_V₁ h c) (weight_real_V₀ h c)))) (Tracks.add (Tracks.mul (Tracks.const (L h 1) (2)) (weight_zero_dt₀ h c)) (Tracks.mul (Tracks.const (L h 1) (c.b)) (weight_real_t₁ h c)))) (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) (fun s => (mul_ne_zero (by norm_num) (Pivot.positive h s).ne')))

private theorem weight_zero_v₀ :
    Tracks (L h 1) (fun s => v₀ c (Lead.zero (low m s))) :=
  (Tracks.mul (Tracks.neg (Tracks.pow ((affine_first h).1) 2)) (Tracks.sub (Tracks.mul (Tracks.const (L h 1) (2)) (weight_zero_u₀ h c)) (Tracks.mul ((affine_first h).2.1) (weight_zero_u₁ h c))))

private theorem weight_zero_dg :
    Tracks (L h 1) (fun s => dg c (Lead.zero (low m s))) :=
  (Tracks.sub (Tracks.sub (Tracks.div (Tracks.mul (Tracks.mul (Tracks.neg (Tracks.const (L h 1) (2))) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne'))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) ((affine_first h).2.2.1)) (Tracks.add (Tracks.add (Tracks.const (L h 1) (c.b)) (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).2.1) 2))) ((affine_first h).2.2.2)))) (Tracks.mul (Tracks.pow ((affine_first h).1) 2) (Tracks.add (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.1)) ((affine_first h).2.2.2)) (Tracks.const (L h 1) 0))))

private theorem weight_zero_dw :
    Tracks (L h 1) (fun s => dw c (Lead.zero (low m s))) :=
  (Tracks.add (Tracks.sub (Tracks.add (Tracks.add (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (4)) (Tracks.sub (Tracks.div ((affine_first h).2.2.1) ((affine_first h).1) (fun s => (Pivot.positive h s).ne')) (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.1)))) (Tracks.sub (Tracks.sub (Tracks.div (Tracks.const (L h 1) 0) ((affine_first h).1) (fun s => (Pivot.positive h s).ne')) (Tracks.div (Tracks.pow ((affine_first h).2.2.1) 2) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne')))) (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.2)))) (Tracks.mul (weight_real_g h c) (weight_zero_dg h c))) (Tracks.mul (Tracks.div (Tracks.const (L h 1) (c.l)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num))) (Tracks.sub (Tracks.add (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) ((affine_first h).2.2.1)) (Tracks.add (Tracks.const (L h 1) (c.b)) (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).2.1) 2)))) (Tracks.mul (Tracks.pow ((affine_first h).1) 2) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.1)) ((affine_first h).2.2.2)))) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne')))))) (Tracks.add (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) ((affine_first h).2.2.1)) (Tracks.sub (Tracks.add (Tracks.sub (Tracks.const (L h 1) (c.p 0)) (Tracks.mul ((affine_first h).2.1) (Tracks.const (L h 1) (c.p 1)))) (Tracks.mul (Tracks.pow ((affine_first h).2.1) 2) (Tracks.const (L h 1) (c.p 2)))) (Tracks.const (L h 1) (1)))) (Tracks.mul (Tracks.pow ((affine_first h).1) 2) (Tracks.add (Tracks.mul (Tracks.neg ((affine_first h).2.2.2)) (Tracks.const (L h 1) (c.p 1))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.1)) ((affine_first h).2.2.2)) (Tracks.const (L h 1) (c.p 2))))))) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.p 2))) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne'))))

private theorem weight_zero_M :
    Tracks (L h 1) (fun s => M c (Lead.zero (low m s))) :=
  (Tracks.add (Tracks.add (Tracks.mul ((affine_first h).1) (Tracks.sub (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).1)) ((affine_first h).2.1)))) (Tracks.add (Tracks.sub (Tracks.mul ((affine_first h).1) (Tracks.add (Tracks.mul (weight_real_tau h c) (weight_zero_u₁ h c)) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.b))) (weight_zero_v₁ h c)))) (Tracks.add (Tracks.mul (weight_real_W₁ h c) (weight_zero_u₁ h c)) (Tracks.mul (weight_real_Z₁ h c) (weight_zero_v₀ h c)))) (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.sub (Tracks.sub (Tracks.add (Tracks.add (weight_real_t₂ h c) (Tracks.mul (weight_real_U₀ h c) (weight_zero_u₂ h c))) (Tracks.mul (weight_real_V₁ h c) (weight_zero_v₁ h c))) (Tracks.div (Tracks.sub (Tracks.sub (Tracks.mul ((affine_first h).1) (weight_real_t₂ h c)) (Tracks.mul (weight_real_tau h c) (weight_zero_v₁ h c))) (Tracks.mul (Tracks.const (L h 1) (c.a)) (weight_zero_u₁ h c))) ((affine_first h).1) (fun s => (Pivot.positive h s).ne'))) (Tracks.mul (Tracks.mul ((affine_first h).1) ((affine_first h).2.1)) (Tracks.sub (Tracks.mul (weight_real_tau h c) (weight_zero_u₂ h c)) (Tracks.mul (Tracks.const (L h 1) (c.a)) (weight_zero_v₀ h c)))))))) (Tracks.add (Tracks.sub (Tracks.sub (weight_zero_dw h c) (Tracks.mul ((affine_first h).2.2.1) (weight_zero_v₀ h c))) (Tracks.mul (Tracks.div (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne'))) (weight_zero_u₂ h c))) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.add (Tracks.mul ((affine_first h).2.2.1) ((affine_first h).2.1)) (Tracks.mul ((affine_first h).1) ((affine_first h).2.2.2)))) (weight_zero_v₁ h c))))

private theorem weight_zero_pre :
    Tracks (L h 1) (fun s => pre c (Lead.zero (low m s))) :=
  (Tracks.sub (Tracks.div (Tracks.neg (weight_zero_u₁ h c)) ((affine_first h).1) (fun s => (Pivot.positive h s).ne')) (Tracks.mul (Tracks.mul ((affine_first h).1) ((affine_first h).2.1)) (weight_zero_v₀ h c)))

private theorem weight_zero_rho :
    Tracks (L h 1) (fun s => rho c (Lead.zero (low m s))) :=
  (Tracks.add (weight_zero_M h c) (Tracks.mul (Tracks.const (L h 1) (c.a)) (weight_zero_pre h c)))

private theorem weight_zero_total (ha : c.a ≠ 0) :
    Tracks (L h 1) (fun s => total c (Lead.zero (low m s))) :=
  (Tracks.div (weight_zero_rho h c) (Tracks.const (L h 1) (c.a)) (fun _ => ha))

theorem weight_low (ha : c.a ≠ 0)
    (f : Fiber δ (inc (curvature h)) (inc (shear h))) (der : ∀ x ∈ L h 1, f.W 1 (δ x)) :
    Tracks (L h 1) (fun s => Lead.reduced c (low m s)) ∧
      ∃ a : R, f.W 1 (inc a) ∧ ∀ s, a.val s = (Lead.remainder c (low m s) : ℂ) :=
  ⟨(weight_zero_total h c ha),(weight_real_remainder h c ha f der)⟩

end QSR.Integration.Ord.AxisField
