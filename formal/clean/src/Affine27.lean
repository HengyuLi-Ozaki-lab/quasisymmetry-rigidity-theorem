import AffineOps27

/-! Generated with python3 -B MakeAffine27.py. The first evaluation sets
both accelerations to zero. The second uses ordinary products only when
at most one factor requires a pole scale. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Lead
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 2500000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (c : Coeff) {O : ValuationSubring K} {e : K}

private theorem affine_real_g :
    Tracks (L h 1) (fun s => g c (low m s)) :=
  (Tracks.sub (Tracks.div (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne'))) (Tracks.mul (Tracks.pow ((affine_first h).1) 2) (Tracks.add (Tracks.add (Tracks.const (L h 1) (c.b)) (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).2.1) 2))) ((affine_first h).2.2.2))))

private theorem affine_real_tau :
    Tracks (L h 1) (fun s => tau c (low m s)) :=
  (Tracks.sub (Tracks.div (Tracks.add (affine_real_g h c) (Tracks.const (L h 1) (c.l))) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num))) (Tracks.div (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne'))))

private theorem affine_real_V₀ :
    Tracks (L h 1) (fun s => V₀ c (low m s)) :=
  (Tracks.add (Tracks.add (Tracks.mul ((affine_first h).2.2.1) ((affine_first h).2.1)) (Tracks.mul ((affine_first h).1) ((affine_first h).2.2.2))) (Tracks.div (affine_real_tau h c) ((affine_first h).1) (fun s => (Pivot.positive h s).ne')))

private theorem affine_real_xr :
    Tracks (L h 1) (fun s => xr c (low m s)) :=
  (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) (Tracks.add (Tracks.mul (Tracks.const (L h 1) (2)) (affine_real_V₀ h c)) (Tracks.mul (Tracks.const (L h 1) (c.b)) ((affine_first h).1)))) (Tracks.div (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.neg (Tracks.const (L h 1) (2))) (affine_real_tau h c)) ((affine_first h).1)) (Tracks.div (Tracks.const (L h 1) (c.a)) ((affine_first h).1) (fun s => (Pivot.positive h s).ne'))) ((affine_first h).1) (fun s => (Pivot.positive h s).ne'))) (Tracks.mul (Tracks.mul ((affine_first h).1) ((affine_first h).2.1)) (Tracks.sub (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).1)) ((affine_first h).2.1))))) (Tracks.const (L h 1) (c.K)))

private theorem affine_real_U₀ :
    Tracks (L h 1) (fun s => U₀ c (low m s)) :=
  (Tracks.sub (Tracks.div (Tracks.neg ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne'))) (Tracks.mul (Tracks.mul (affine_real_tau h c) ((affine_first h).1)) ((affine_first h).2.1)))

private theorem affine_real_V₁ :
    Tracks (L h 1) (fun s => V₁ c (low m s)) :=
  (Tracks.add (affine_real_V₀ h c) (Tracks.mul (Tracks.const (L h 1) (c.b)) ((affine_first h).1)))

private theorem affine_real_dt₀ (EV : ∀ x ∈ L h 1, x ∈ O) (he : e ∈ O) (der : ∀ x ∈ L h 1, e * δ x ∈ O) :
    ScaledTrack O e (fun s => dt₀ c (low m s)) :=
  (ScaledTrack.add (ScaledTrack.sub (ScaledTrack.sub (ScaledTrack.of_base EV he (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.neg (Tracks.const (L h 1) (c.b))) ((affine_first h).2.2.1)) ((affine_first h).2.1)) ((affine_first h).1)) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.b)) ((affine_first h).2.2.2)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.mul (Tracks.pow ((affine_first h).2.2.1) 2) (Tracks.pow ((affine_first h).2.1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.mul (Tracks.const (L h 1) (3)) (Tracks.pow ((affine_first h).2.2.1) 2)) (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.pow ((affine_first h).1) 4)) (fun s => (mul_ne_zero (by norm_num) (pow_ne_zero 4 (Pivot.positive h s).ne'))))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) ((affine_first h).2.2.2)) ((affine_first h).2.1)) ((affine_first h).1))) (Tracks.div (Tracks.mul (Tracks.pow ((affine_first h).2.2.2) 2) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num))))) (ScaledTrack.div EV (ScaledTrack.mul EV (ScaledTrack.mul EV ((affine_second h der).2) ((affine_first h).2.1)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (ScaledTrack.div EV (ScaledTrack.mul EV (ScaledTrack.mul EV ((affine_second h der).1) (Tracks.pow ((affine_first h).2.1) 2)) ((affine_first h).1)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (ScaledTrack.div EV ((affine_second h der).1) (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.pow ((affine_first h).1) 3)) (fun s => (mul_ne_zero (by norm_num) (pow_ne_zero 3 (Pivot.positive h s).ne')))))

private theorem affine_real_t₁ :
    Tracks (L h 1) (fun s => t₁ c (low m s)) :=
  (Tracks.div (Tracks.sub (Tracks.add (Tracks.mul (Tracks.sub (Tracks.sub (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).2.1) 2)) (Tracks.const (L h 1) (c.b))) ((affine_first h).2.2.2)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.div (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne')))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) ((affine_first h).2.1)) ((affine_first h).1))) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))

private theorem affine_real_u₀ (EV : ∀ x ∈ L h 1, x ∈ O) (he : e ∈ O) (der : ∀ x ∈ L h 1, e * δ x ∈ O) :
    ScaledTrack O e (fun s => u₀ c (low m s)) :=
  (ScaledTrack.div EV (ScaledTrack.add (ScaledTrack.of_base EV he (Tracks.add (Tracks.const (L h 1) (c.p 0)) (Tracks.add (Tracks.add (Tracks.neg (Tracks.const (L h 1) (1))) (Tracks.pow (affine_real_U₀ h c) 2)) (Tracks.mul (affine_real_V₁ h c) (affine_real_V₀ h c))))) (ScaledTrack.add (ScaledTrack.left EV (Tracks.const (L h 1) (2)) (affine_real_dt₀ h c EV he der)) (ScaledTrack.of_base EV he (Tracks.mul (Tracks.const (L h 1) (c.b)) (affine_real_t₁ h c))))) (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) (fun s => (mul_ne_zero (by norm_num) (Pivot.positive h s).ne')))

private theorem affine_real_W₀ :
    Tracks (L h 1) (fun s => W₀ c (low m s)) :=
  (Tracks.mul (Tracks.neg (affine_real_tau h c)) ((affine_first h).1))

private theorem affine_real_W₁ :
    Tracks (L h 1) (fun s => W₁ c (low m s)) :=
  (Tracks.sub (affine_real_W₀ h c) (Tracks.div (Tracks.const (L h 1) (c.a)) ((affine_first h).1) (fun s => (Pivot.positive h s).ne')))

private theorem affine_real_Z₁ :
    Tracks (L h 1) (fun s => Z₁ c (low m s)) :=
  (Tracks.sub ((affine_first h).2.2.1) (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.mul ((affine_first h).1) ((affine_first h).2.1))))

private theorem affine_real_dt₁ (EV : ∀ x ∈ L h 1, x ∈ O) (he : e ∈ O) (der : ∀ x ∈ L h 1, e * δ x ∈ O) :
    ScaledTrack O e (fun s => dt₁ c (low m s)) :=
  (ScaledTrack.sub (ScaledTrack.sub (ScaledTrack.of_base EV he (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.add (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).2.1) 2)) ((affine_first h).1)) (Tracks.div (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne')))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.2)) ((affine_first h).2.1)) (Tracks.pow ((affine_first h).1) 2))) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.b)) ((affine_first h).2.2.1)) ((affine_first h).1))) (Tracks.mul (Tracks.pow ((affine_first h).2.2.1) 2) ((affine_first h).2.1))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) ((affine_first h).2.2.2)) ((affine_first h).1)))) (ScaledTrack.div EV (ScaledTrack.mul EV ((affine_second h der).2) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (ScaledTrack.mul EV (ScaledTrack.mul EV ((affine_second h der).1) ((affine_first h).2.1)) ((affine_first h).1)))

private theorem affine_real_t₂ :
    Tracks (L h 1) (fun s => t₂ c (low m s)) :=
  (Tracks.div (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.1)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.mul ((affine_first h).2.2.1) ((affine_first h).1))) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))

private theorem affine_real_t₀ :
    Tracks (L h 1) (fun s => t₀ c (low m s)) :=
  (Tracks.div (Tracks.neg (Tracks.sub (Tracks.add (Tracks.mul (Tracks.mul (Tracks.add (Tracks.const (L h 1) (c.b)) ((affine_first h).2.2.2)) ((affine_first h).2.1)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.mul (Tracks.mul ((affine_first h).2.2.1) (Tracks.pow ((affine_first h).2.1) 2)) ((affine_first h).1))) (Tracks.div ((affine_first h).2.2.1) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne'))))) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))

private theorem affine_real_u₁ (EV : ∀ x ∈ L h 1, x ∈ O) (he : e ∈ O) (der : ∀ x ∈ L h 1, e * δ x ∈ O) :
    ScaledTrack O e (fun s => u₁ c (low m s)) :=
  (ScaledTrack.div EV (ScaledTrack.add (ScaledTrack.of_base EV he (Tracks.add (Tracks.const (L h 1) (c.p 1)) (Tracks.add (Tracks.add (Tracks.add (Tracks.mul (affine_real_U₀ h c) (affine_real_W₀ h c)) (Tracks.mul (affine_real_V₁ h c) ((affine_first h).2.2.1))) (Tracks.mul (affine_real_W₁ h c) (affine_real_U₀ h c))) (Tracks.mul (affine_real_Z₁ h c) (affine_real_V₀ h c))))) (ScaledTrack.add (ScaledTrack.left EV (Tracks.const (L h 1) (2)) (affine_real_dt₁ h c EV he der)) (ScaledTrack.of_base EV he (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.b)) (Tracks.const (L h 1) (2))) (affine_real_t₂ h c)) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.const (L h 1) (2))) (affine_real_t₀ h c)))))) (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) (fun s => (mul_ne_zero (by norm_num) (Pivot.positive h s).ne')))

private theorem affine_real_v₀ (EV : ∀ x ∈ L h 1, x ∈ O) (he : e ∈ O) (der : ∀ x ∈ L h 1, e * δ x ∈ O) :
    ScaledTrack O e (fun s => v₀ c (low m s)) :=
  (ScaledTrack.left EV (Tracks.neg (Tracks.pow ((affine_first h).1) 2)) (ScaledTrack.sub (ScaledTrack.left EV (Tracks.const (L h 1) (2)) (affine_real_u₀ h c EV he der)) (ScaledTrack.left EV ((affine_first h).2.1) (affine_real_u₁ h c EV he der))))

private theorem affine_real_dt₂ (EV : ∀ x ∈ L h 1, x ∈ O) (he : e ∈ O) (der : ∀ x ∈ L h 1, e * δ x ∈ O) :
    ScaledTrack O e (fun s => dt₂ c (low m s)) :=
  (ScaledTrack.sub (ScaledTrack.of_base EV he (Tracks.sub (Tracks.add (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.1)) ((affine_first h).2.1)) ((affine_first h).1)) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.2)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.pow ((affine_first h).2.2.1) 2) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num))))) (ScaledTrack.div EV (ScaledTrack.mul EV ((affine_second h der).1) ((affine_first h).1)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num))))

private theorem affine_real_u₂ (EV : ∀ x ∈ L h 1, x ∈ O) (he : e ∈ O) (der : ∀ x ∈ L h 1, e * δ x ∈ O) :
    ScaledTrack O e (fun s => u₂ c (low m s)) :=
  (ScaledTrack.div EV (ScaledTrack.add (ScaledTrack.of_base EV he (Tracks.add (Tracks.const (L h 1) (c.p 2)) (Tracks.add (Tracks.mul (affine_real_W₁ h c) (affine_real_W₀ h c)) (Tracks.mul (affine_real_Z₁ h c) ((affine_first h).2.2.1))))) (ScaledTrack.sub (ScaledTrack.left EV (Tracks.const (L h 1) (2)) (affine_real_dt₂ h c EV he der)) (ScaledTrack.of_base EV he (Tracks.mul (Tracks.const (L h 1) (c.a)) (affine_real_t₁ h c))))) (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) (fun s => (mul_ne_zero (by norm_num) (Pivot.positive h s).ne')))

private theorem affine_real_v₁ (EV : ∀ x ∈ L h 1, x ∈ O) (he : e ∈ O) (der : ∀ x ∈ L h 1, e * δ x ∈ O) :
    ScaledTrack O e (fun s => v₁ c (low m s)) :=
  (ScaledTrack.div EV (ScaledTrack.left EV (Tracks.neg (Tracks.pow ((affine_first h).1) 2)) (ScaledTrack.sub (affine_real_u₁ h c EV he der) (ScaledTrack.left EV (Tracks.mul ((affine_first h).2.1) (Tracks.const (L h 1) (2))) (affine_real_u₂ h c EV he der)))) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))

private theorem affine_real_x₀ (EV : ∀ x ∈ L h 1, x ∈ O) (he : e ∈ O) (der : ∀ x ∈ L h 1, e * δ x ∈ O) :
    ScaledTrack O e (fun s => x₀ c (low m s)) :=
  (ScaledTrack.add (ScaledTrack.sub (ScaledTrack.sub (ScaledTrack.sub (ScaledTrack.add (ScaledTrack.left EV (Tracks.const (L h 1) (2)) (ScaledTrack.sub (ScaledTrack.left EV ((affine_first h).1) (ScaledTrack.add (ScaledTrack.left EV (affine_real_tau h c) (affine_real_u₀ h c EV he der)) (ScaledTrack.left EV (Tracks.const (L h 1) (c.b)) (affine_real_v₀ h c EV he der)))) (ScaledTrack.left EV (affine_real_W₁ h c) (affine_real_u₀ h c EV he der)))) (ScaledTrack.add (ScaledTrack.add (ScaledTrack.of_base EV he (affine_real_t₁ h c)) (ScaledTrack.left EV (affine_real_U₀ h c) (affine_real_u₁ h c EV he der))) (ScaledTrack.left EV (affine_real_V₁ h c) (affine_real_v₀ h c EV he der)))) (ScaledTrack.div EV (ScaledTrack.sub (ScaledTrack.add (ScaledTrack.sub (ScaledTrack.of_base EV he (Tracks.mul ((affine_first h).1) (affine_real_t₁ h c))) (ScaledTrack.left EV (affine_real_tau h c) (affine_real_v₀ h c EV he der))) (ScaledTrack.left EV (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.b))) (affine_real_u₂ h c EV he der))) (ScaledTrack.left EV (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) (affine_real_u₀ h c EV he der))) ((affine_first h).1) (fun s => (Pivot.positive h s).ne'))) (ScaledTrack.left EV (Tracks.mul ((affine_first h).1) ((affine_first h).2.1)) (ScaledTrack.add (ScaledTrack.left EV (affine_real_tau h c) (affine_real_u₁ h c EV he der)) (ScaledTrack.left EV (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.b))) (affine_real_v₁ h c EV he der))))) (ScaledTrack.left EV (Tracks.div ((affine_first h).2.2.1) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne'))) (affine_real_u₁ h c EV he der))) (ScaledTrack.left EV (Tracks.add (Tracks.mul ((affine_first h).2.2.1) ((affine_first h).2.1)) (Tracks.mul ((affine_first h).1) ((affine_first h).2.2.2))) (affine_real_v₀ h c EV he der)))

private theorem affine_real_dg (EV : ∀ x ∈ L h 1, x ∈ O) (he : e ∈ O) (der : ∀ x ∈ L h 1, e * δ x ∈ O) :
    ScaledTrack O e (fun s => dg c (low m s)) :=
  (ScaledTrack.sub (ScaledTrack.of_base EV he (Tracks.sub (Tracks.div (Tracks.mul (Tracks.mul (Tracks.neg (Tracks.const (L h 1) (2))) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne'))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) ((affine_first h).2.2.1)) (Tracks.add (Tracks.add (Tracks.const (L h 1) (c.b)) (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).2.1) 2))) ((affine_first h).2.2.2))))) (ScaledTrack.left EV (Tracks.pow ((affine_first h).1) 2) (ScaledTrack.add (ScaledTrack.of_base EV he (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.1)) ((affine_first h).2.2.2))) ((affine_second h der).2))))

private theorem affine_real_dw (EV : ∀ x ∈ L h 1, x ∈ O) (he : e ∈ O) (der : ∀ x ∈ L h 1, e * δ x ∈ O) :
    ScaledTrack O e (fun s => dw c (low m s)) :=
  (ScaledTrack.add (ScaledTrack.sub (ScaledTrack.add (ScaledTrack.add (ScaledTrack.left EV (Tracks.mul (Tracks.const (L h 1) (4)) (Tracks.sub (Tracks.div ((affine_first h).2.2.1) ((affine_first h).1) (fun s => (Pivot.positive h s).ne')) (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.1)))) (ScaledTrack.sub (ScaledTrack.sub (ScaledTrack.div EV ((affine_second h der).1) ((affine_first h).1) (fun s => (Pivot.positive h s).ne')) (ScaledTrack.of_base EV he (Tracks.div (Tracks.pow ((affine_first h).2.2.1) 2) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne'))))) (ScaledTrack.of_base EV he (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.2))))) (ScaledTrack.left EV (affine_real_g h c) (affine_real_dg h c EV he der))) (ScaledTrack.of_base EV he (Tracks.mul (Tracks.div (Tracks.const (L h 1) (c.l)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num))) (Tracks.sub (Tracks.add (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) ((affine_first h).2.2.1)) (Tracks.add (Tracks.const (L h 1) (c.b)) (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).2.1) 2)))) (Tracks.mul (Tracks.pow ((affine_first h).1) 2) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.1)) ((affine_first h).2.2.2)))) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne'))))))) (ScaledTrack.of_base EV he (Tracks.add (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) ((affine_first h).2.2.1)) (Tracks.sub (Tracks.add (Tracks.sub (Tracks.const (L h 1) (c.p 0)) (Tracks.mul ((affine_first h).2.1) (Tracks.const (L h 1) (c.p 1)))) (Tracks.mul (Tracks.pow ((affine_first h).2.1) 2) (Tracks.const (L h 1) (c.p 2)))) (Tracks.const (L h 1) (1)))) (Tracks.mul (Tracks.pow ((affine_first h).1) 2) (Tracks.add (Tracks.mul (Tracks.neg ((affine_first h).2.2.2)) (Tracks.const (L h 1) (c.p 1))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.1)) ((affine_first h).2.2.2)) (Tracks.const (L h 1) (c.p 2)))))))) (ScaledTrack.of_base EV he (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.p 2))) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne')))))

private theorem affine_real_M (EV : ∀ x ∈ L h 1, x ∈ O) (he : e ∈ O) (der : ∀ x ∈ L h 1, e * δ x ∈ O) :
    ScaledTrack O e (fun s => M c (low m s)) :=
  (ScaledTrack.add (ScaledTrack.add (ScaledTrack.of_base EV he (Tracks.mul ((affine_first h).1) (Tracks.sub (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).1)) ((affine_first h).2.1))))) (ScaledTrack.add (ScaledTrack.sub (ScaledTrack.left EV ((affine_first h).1) (ScaledTrack.add (ScaledTrack.left EV (affine_real_tau h c) (affine_real_u₁ h c EV he der)) (ScaledTrack.left EV (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.b))) (affine_real_v₁ h c EV he der)))) (ScaledTrack.add (ScaledTrack.left EV (affine_real_W₁ h c) (affine_real_u₁ h c EV he der)) (ScaledTrack.left EV (affine_real_Z₁ h c) (affine_real_v₀ h c EV he der)))) (ScaledTrack.left EV (Tracks.const (L h 1) (2)) (ScaledTrack.sub (ScaledTrack.sub (ScaledTrack.add (ScaledTrack.add (ScaledTrack.of_base EV he (affine_real_t₂ h c)) (ScaledTrack.left EV (affine_real_U₀ h c) (affine_real_u₂ h c EV he der))) (ScaledTrack.left EV (affine_real_V₁ h c) (affine_real_v₁ h c EV he der))) (ScaledTrack.div EV (ScaledTrack.sub (ScaledTrack.sub (ScaledTrack.of_base EV he (Tracks.mul ((affine_first h).1) (affine_real_t₂ h c))) (ScaledTrack.left EV (affine_real_tau h c) (affine_real_v₁ h c EV he der))) (ScaledTrack.left EV (Tracks.const (L h 1) (c.a)) (affine_real_u₁ h c EV he der))) ((affine_first h).1) (fun s => (Pivot.positive h s).ne'))) (ScaledTrack.left EV (Tracks.mul ((affine_first h).1) ((affine_first h).2.1)) (ScaledTrack.sub (ScaledTrack.left EV (affine_real_tau h c) (affine_real_u₂ h c EV he der)) (ScaledTrack.left EV (Tracks.const (L h 1) (c.a)) (affine_real_v₀ h c EV he der)))))))) (ScaledTrack.add (ScaledTrack.sub (ScaledTrack.sub (affine_real_dw h c EV he der) (ScaledTrack.left EV ((affine_first h).2.2.1) (affine_real_v₀ h c EV he der))) (ScaledTrack.left EV (Tracks.div (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne'))) (affine_real_u₂ h c EV he der))) (ScaledTrack.left EV (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.add (Tracks.mul ((affine_first h).2.2.1) ((affine_first h).2.1)) (Tracks.mul ((affine_first h).1) ((affine_first h).2.2.2)))) (affine_real_v₁ h c EV he der))))

private theorem affine_real_remainder (ha : c.a ≠ 0) (EV : ∀ x ∈ L h 1, x ∈ O) (he : e ∈ O) (der : ∀ x ∈ L h 1, e * δ x ∈ O) :
    ScaledTrack O e (fun s => remainder c (low m s)) :=
  (ScaledTrack.add (ScaledTrack.add (ScaledTrack.of_base EV he (affine_real_xr h c)) (affine_real_x₀ h c EV he der)) (ScaledTrack.div EV (ScaledTrack.left EV (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.1)) (Tracks.div (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) ((affine_first h).1) (fun s => (Pivot.positive h s).ne'))) (affine_real_M h c EV he der)) (Tracks.const (L h 1) (c.a)) (fun _ => ha)))

private theorem affine_zero_dt₁ :
    Tracks (L h 1) (fun s => dt₁ c (Lead.zero (low m s))) :=
  (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.add (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).2.1) 2)) ((affine_first h).1)) (Tracks.div (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne')))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.2)) ((affine_first h).2.1)) (Tracks.pow ((affine_first h).1) 2))) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.b)) ((affine_first h).2.2.1)) ((affine_first h).1))) (Tracks.mul (Tracks.pow ((affine_first h).2.2.1) 2) ((affine_first h).2.1))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) ((affine_first h).2.2.2)) ((affine_first h).1))) (Tracks.div (Tracks.mul (Tracks.const (L h 1) 0) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) 0) ((affine_first h).2.1)) ((affine_first h).1)))

private theorem affine_zero_u₁ :
    Tracks (L h 1) (fun s => u₁ c (Lead.zero (low m s))) :=
  (Tracks.div (Tracks.add (Tracks.add (Tracks.const (L h 1) (c.p 1)) (Tracks.add (Tracks.add (Tracks.add (Tracks.mul (affine_real_U₀ h c) (affine_real_W₀ h c)) (Tracks.mul (affine_real_V₁ h c) ((affine_first h).2.2.1))) (Tracks.mul (affine_real_W₁ h c) (affine_real_U₀ h c))) (Tracks.mul (affine_real_Z₁ h c) (affine_real_V₀ h c)))) (Tracks.add (Tracks.mul (Tracks.const (L h 1) (2)) (affine_zero_dt₁ h c)) (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.b)) (Tracks.const (L h 1) (2))) (affine_real_t₂ h c)) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.const (L h 1) (2))) (affine_real_t₀ h c))))) (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) (fun s => (mul_ne_zero (by norm_num) (Pivot.positive h s).ne')))

private theorem affine_zero_dt₂ :
    Tracks (L h 1) (fun s => dt₂ c (Lead.zero (low m s))) :=
  (Tracks.sub (Tracks.sub (Tracks.add (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.1)) ((affine_first h).2.1)) ((affine_first h).1)) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.2)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.pow ((affine_first h).2.2.1) 2) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.mul (Tracks.const (L h 1) 0) ((affine_first h).1)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num))))

private theorem affine_zero_u₂ :
    Tracks (L h 1) (fun s => u₂ c (Lead.zero (low m s))) :=
  (Tracks.div (Tracks.add (Tracks.add (Tracks.const (L h 1) (c.p 2)) (Tracks.add (Tracks.mul (affine_real_W₁ h c) (affine_real_W₀ h c)) (Tracks.mul (affine_real_Z₁ h c) ((affine_first h).2.2.1)))) (Tracks.sub (Tracks.mul (Tracks.const (L h 1) (2)) (affine_zero_dt₂ h c)) (Tracks.mul (Tracks.const (L h 1) (c.a)) (affine_real_t₁ h c)))) (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) (fun s => (mul_ne_zero (by norm_num) (Pivot.positive h s).ne')))

private theorem affine_zero_v₁ :
    Tracks (L h 1) (fun s => v₁ c (Lead.zero (low m s))) :=
  (Tracks.div (Tracks.mul (Tracks.neg (Tracks.pow ((affine_first h).1) 2)) (Tracks.sub (affine_zero_u₁ h c) (Tracks.mul (Tracks.mul ((affine_first h).2.1) (Tracks.const (L h 1) (2))) (affine_zero_u₂ h c)))) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))

private theorem affine_zero_dt₀ :
    Tracks (L h 1) (fun s => dt₀ c (Lead.zero (low m s))) :=
  (Tracks.add (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.sub (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.neg (Tracks.const (L h 1) (c.b))) ((affine_first h).2.2.1)) ((affine_first h).2.1)) ((affine_first h).1)) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.b)) ((affine_first h).2.2.2)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.mul (Tracks.pow ((affine_first h).2.2.1) 2) (Tracks.pow ((affine_first h).2.1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.mul (Tracks.const (L h 1) (3)) (Tracks.pow ((affine_first h).2.2.1) 2)) (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.pow ((affine_first h).1) 4)) (fun s => (mul_ne_zero (by norm_num) (pow_ne_zero 4 (Pivot.positive h s).ne'))))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) ((affine_first h).2.2.2)) ((affine_first h).2.1)) ((affine_first h).1))) (Tracks.div (Tracks.mul (Tracks.pow ((affine_first h).2.2.2) 2) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) 0) ((affine_first h).2.1)) (Tracks.pow ((affine_first h).1) 2)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) 0) (Tracks.pow ((affine_first h).2.1) 2)) ((affine_first h).1)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num)))) (Tracks.div (Tracks.const (L h 1) 0) (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.pow ((affine_first h).1) 3)) (fun s => (mul_ne_zero (by norm_num) (pow_ne_zero 3 (Pivot.positive h s).ne')))))

private theorem affine_zero_u₀ :
    Tracks (L h 1) (fun s => u₀ c (Lead.zero (low m s))) :=
  (Tracks.div (Tracks.add (Tracks.add (Tracks.const (L h 1) (c.p 0)) (Tracks.add (Tracks.add (Tracks.neg (Tracks.const (L h 1) (1))) (Tracks.pow (affine_real_U₀ h c) 2)) (Tracks.mul (affine_real_V₁ h c) (affine_real_V₀ h c)))) (Tracks.add (Tracks.mul (Tracks.const (L h 1) (2)) (affine_zero_dt₀ h c)) (Tracks.mul (Tracks.const (L h 1) (c.b)) (affine_real_t₁ h c)))) (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) (fun s => (mul_ne_zero (by norm_num) (Pivot.positive h s).ne')))

private theorem affine_zero_v₀ :
    Tracks (L h 1) (fun s => v₀ c (Lead.zero (low m s))) :=
  (Tracks.mul (Tracks.neg (Tracks.pow ((affine_first h).1) 2)) (Tracks.sub (Tracks.mul (Tracks.const (L h 1) (2)) (affine_zero_u₀ h c)) (Tracks.mul ((affine_first h).2.1) (affine_zero_u₁ h c))))

private theorem affine_zero_dg :
    Tracks (L h 1) (fun s => dg c (Lead.zero (low m s))) :=
  (Tracks.sub (Tracks.sub (Tracks.div (Tracks.mul (Tracks.mul (Tracks.neg (Tracks.const (L h 1) (2))) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne'))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) ((affine_first h).2.2.1)) (Tracks.add (Tracks.add (Tracks.const (L h 1) (c.b)) (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).2.1) 2))) ((affine_first h).2.2.2)))) (Tracks.mul (Tracks.pow ((affine_first h).1) 2) (Tracks.add (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.1)) ((affine_first h).2.2.2)) (Tracks.const (L h 1) 0))))

private theorem affine_zero_dw :
    Tracks (L h 1) (fun s => dw c (Lead.zero (low m s))) :=
  (Tracks.add (Tracks.sub (Tracks.add (Tracks.add (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (4)) (Tracks.sub (Tracks.div ((affine_first h).2.2.1) ((affine_first h).1) (fun s => (Pivot.positive h s).ne')) (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.1)))) (Tracks.sub (Tracks.sub (Tracks.div (Tracks.const (L h 1) 0) ((affine_first h).1) (fun s => (Pivot.positive h s).ne')) (Tracks.div (Tracks.pow ((affine_first h).2.2.1) 2) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne')))) (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).2.2.2)))) (Tracks.mul (affine_real_g h c) (affine_zero_dg h c))) (Tracks.mul (Tracks.div (Tracks.const (L h 1) (c.l)) (Tracks.const (L h 1) (2)) (fun _ => (by norm_num))) (Tracks.sub (Tracks.add (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) ((affine_first h).2.2.1)) (Tracks.add (Tracks.const (L h 1) (c.b)) (Tracks.mul (Tracks.const (L h 1) (c.a)) (Tracks.pow ((affine_first h).2.1) 2)))) (Tracks.mul (Tracks.pow ((affine_first h).1) 2) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.1)) ((affine_first h).2.2.2)))) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.a))) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne')))))) (Tracks.add (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).1)) ((affine_first h).2.2.1)) (Tracks.sub (Tracks.add (Tracks.sub (Tracks.const (L h 1) (c.p 0)) (Tracks.mul ((affine_first h).2.1) (Tracks.const (L h 1) (c.p 1)))) (Tracks.mul (Tracks.pow ((affine_first h).2.1) 2) (Tracks.const (L h 1) (c.p 2)))) (Tracks.const (L h 1) (1)))) (Tracks.mul (Tracks.pow ((affine_first h).1) 2) (Tracks.add (Tracks.mul (Tracks.neg ((affine_first h).2.2.2)) (Tracks.const (L h 1) (c.p 1))) (Tracks.mul (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.1)) ((affine_first h).2.2.2)) (Tracks.const (L h 1) (c.p 2))))))) (Tracks.div (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.p 2))) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 3) (fun s => (pow_ne_zero 3 (Pivot.positive h s).ne'))))

private theorem affine_zero_M :
    Tracks (L h 1) (fun s => M c (Lead.zero (low m s))) :=
  (Tracks.add (Tracks.add (Tracks.mul ((affine_first h).1) (Tracks.sub (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (c.a)) ((affine_first h).1)) ((affine_first h).2.1)))) (Tracks.add (Tracks.sub (Tracks.mul ((affine_first h).1) (Tracks.add (Tracks.mul (affine_real_tau h c) (affine_zero_u₁ h c)) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.const (L h 1) (c.b))) (affine_zero_v₁ h c)))) (Tracks.add (Tracks.mul (affine_real_W₁ h c) (affine_zero_u₁ h c)) (Tracks.mul (affine_real_Z₁ h c) (affine_zero_v₀ h c)))) (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.sub (Tracks.sub (Tracks.add (Tracks.add (affine_real_t₂ h c) (Tracks.mul (affine_real_U₀ h c) (affine_zero_u₂ h c))) (Tracks.mul (affine_real_V₁ h c) (affine_zero_v₁ h c))) (Tracks.div (Tracks.sub (Tracks.sub (Tracks.mul ((affine_first h).1) (affine_real_t₂ h c)) (Tracks.mul (affine_real_tau h c) (affine_zero_v₁ h c))) (Tracks.mul (Tracks.const (L h 1) (c.a)) (affine_zero_u₁ h c))) ((affine_first h).1) (fun s => (Pivot.positive h s).ne'))) (Tracks.mul (Tracks.mul ((affine_first h).1) ((affine_first h).2.1)) (Tracks.sub (Tracks.mul (affine_real_tau h c) (affine_zero_u₂ h c)) (Tracks.mul (Tracks.const (L h 1) (c.a)) (affine_zero_v₀ h c)))))))) (Tracks.add (Tracks.sub (Tracks.sub (affine_zero_dw h c) (Tracks.mul ((affine_first h).2.2.1) (affine_zero_v₀ h c))) (Tracks.mul (Tracks.div (Tracks.mul (Tracks.const (L h 1) (2)) ((affine_first h).2.2.1)) (Tracks.pow ((affine_first h).1) 2) (fun s => (pow_ne_zero 2 (Pivot.positive h s).ne'))) (affine_zero_u₂ h c))) (Tracks.mul (Tracks.mul (Tracks.const (L h 1) (2)) (Tracks.add (Tracks.mul ((affine_first h).2.2.1) ((affine_first h).2.1)) (Tracks.mul ((affine_first h).1) ((affine_first h).2.2.2)))) (affine_zero_v₁ h c))))

private theorem affine_zero_pre :
    Tracks (L h 1) (fun s => pre c (Lead.zero (low m s))) :=
  (Tracks.sub (Tracks.div (Tracks.neg (affine_zero_u₁ h c)) ((affine_first h).1) (fun s => (Pivot.positive h s).ne')) (Tracks.mul (Tracks.mul ((affine_first h).1) ((affine_first h).2.1)) (affine_zero_v₀ h c)))

private theorem affine_zero_rho :
    Tracks (L h 1) (fun s => rho c (Lead.zero (low m s))) :=
  (Tracks.add (affine_zero_M h c) (Tracks.mul (Tracks.const (L h 1) (c.a)) (affine_zero_pre h c)))

private theorem affine_zero_total (ha : c.a ≠ 0) :
    Tracks (L h 1) (fun s => total c (Lead.zero (low m s))) :=
  (Tracks.div (affine_zero_rho h c) (Tracks.const (L h 1) (c.a)) (fun _ => ha))

theorem affine_low (ha : c.a ≠ 0) (EV : ∀ x ∈ L h 1, x ∈ O)
    (he : e ∈ O) (der : ∀ x ∈ L h 1, e * δ x ∈ O) :
    Tracks (L h 1) (fun s => Lead.reduced c (low m s)) ∧
      ∃ a : R, e * inc a ∈ O ∧ ∀ s, a.val s = (Lead.remainder c (low m s) : ℂ) :=
  ⟨(affine_zero_total h c ha),(affine_real_remainder h c ha EV he der)⟩

end QSR.Integration.Ord.AxisField
