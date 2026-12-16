import FlowN1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z l a b : K} {n : ℕ}
variable {η w f g : K} {d i j p q t r s u : ℕ}

noncomputable def vjetN1 (η x y v : K) : ℕ → K :=
  Nat.rec v (fun n a => timeW1m η a - (-y+(n:K)*(2*x-y))*a)

noncomputable def ljetN1 (η x y : K) : ℕ → K :=
  Nat.rec x (fun n a => timeW1m η a - (2*x-y+(n:K)*(2*x-y))*a)

theorem vZeroN1 (η x y v : K) : vjetN1 η x y v 0=v := rfl
theorem lZeroN1 (η x y : K) : ljetN1 η x y 0=x := rfl
theorem vSuccN1 (η x y v : K) (n : ℕ) : vjetN1 η x y v (n+1)=
    timeW1m η (vjetN1 η x y v n) - (-y+(n:K)*(2*x-y))*vjetN1 η x y v n := rfl
theorem lSuccN1 (η x y : K) (n : ℕ) : ljetN1 η x y (n+1)=
    timeW1m η (ljetN1 η x y n) - (2*x-y+(n:K)*(2*x-y))*ljetN1 η x y n := rfl

def pN1 (η x y v : K) :=
  let V := vjetN1 η x y v
  4*(V 2*v+V 1^2-2*V 1*v*x)

def gN1 (η x y v : K) :=
  let V := vjetN1 η x y v
  24*v^2*(8*V 1^2-6*V 1*v*x-v^2*ljetN1 η x y 1+4*v^2*x^2)

def hN1 (η x y z w v : K) :=
  let V := vjetN1 η x y v
  let L := ljetN1 η x y
  12*z*v^2*(13*V 1*w+5*v^2)-48*fastW1k x (L 1) (L 2) (L 3) v (V 1) (V 2) (V 3)

theorem vjetRealN1 {c : K} (hc : timeW1m η c= -y*c) (he : δ η=2*x-y) (n : ℕ) :
    vjetN1 η x y (c*f) n = c*η^n*δ^[n] f := by
  induction n with
  | zero => simp only [vZeroN1,pow_zero,mul_one,Function.iterate_zero_apply]
  | succ n ih => rw [vSuccN1,ih,scaledN1 _ _ _ _ n hc,he]

theorem ljetRealN1 (hx : x=η*f) (he : δ η=2*x-y) (n : ℕ) :
    ljetN1 η x y n = η*η^n*δ^[n] f := by
  induction n with
  | zero => simp only [lZeroN1,pow_zero,mul_one,Function.iterate_zero_apply,hx]
  | succ n ih =>
    have hη : timeW1m η η=(2*x-y)*η := by rw [timeW1m,he,mul_comm]
    rw [lSuccN1,ih,scaledN1 _ _ _ _ n hη,he]

theorem GradeN1.unscale (co : ConstantsIn O) (c : ℂ) (ne : c≠0)
    (e : GradeN1 O x y z η d i p q (algebraMap ℂ K c*f)) :
    GradeN1 O x y z η d i p q f := by
  have a := e.scale (co c⁻¹) (Derivation.map_algebraMap δ _)
  rwa [map_inv₀,mul_comm _ f,mul_assoc,mul_inv_cancel₀ ((map_ne_zero _).mpr ne),mul_one] at a

theorem GradeN1.strip (co : ConstantsIn O) (n : ℕ) (ne : n≠0)
    (e : GradeN1 O x y z η d i p q ((n:K)*f)) :
    GradeN1 O x y z η d i p q f := by
  apply GradeN1.unscale co (n:ℂ) (Nat.cast_ne_zero.mpr ne)
  rwa [map_natCast]

end QSR.Integration.Ord.AxisField.Lower
