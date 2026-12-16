import Final0y

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.BoundedGn
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x Bound0y
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {r : Remaining}

def Finite (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → k h∈O → Spectrum0x.P h∈O ∧ δ (Time0t.U₀ h)∈O

def Slow (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → k h∉O → X h∈O ∧ FaceZ.torque h∈O

theorem phase (h : Ready u m) (r : Remaining) :
    Bound0y.A h r=δ (U₀ h)-realInclusion (Bound0y.diff m r)*mass h := by
  rw [Bound0y.A,du]
  change U₀ h*(2*X h-_*W h) = _-_* (U₀ h*W h)
  ring

theorem realA (h : Ready u m) (r : Remaining) :
    conjugateK (Bound0y.A h r)=Bound0y.A h r := by
  have rk : conjugateK (k h) = k h := conjugateK_real (g:=Pivot.k m) (fun _ => rfl)
  rw [phase]
  simp only [map_sub,map_mul,map_pow,conjugateK_delta,conjR0h,U₀,mass,rk,(realCoords0h h).2]

theorem constants (spec : Spectrum0x.Spectrum h r) (bounded : Bound0y.Consequences h r)
    (fin : Finite h) (sl : Slow h) :
    ∃ C j : ℝ, Spectrum0x.P h=realInclusion C ∧ Bound0y.A h r=realInclusion j := by
  have reg (O : ValuationSubring K) (co : ConstantsIn O) :
      Spectrum0x.P h∈O ∧ Bound0y.A h r∈O := by
    by_cases out : k h∉O
    · have g := sl O co out
      obtain ⟨_,_,_,_,_,_,_,_,_,_,v,_⟩ := (bounded O co out g.1 g.2).1
      exact ⟨(spec.2.1 O co out).mpr g,as_member v⟩
    have ik := Classical.byContradiction out
    have ij := fin O co ik
    rw [phase]
    exact ⟨ij.1,O.toSubring.sub_mem ij.2 (O.toSubring.mul_mem
      (as_member (co.specialize (Bound0y.diff m r:ℂ))) (mass_mem_of_regular co ik ij.1))⟩
  obtain ⟨C,u⟩ := real_of_regular (realP h) (fun O co => (reg O co).1)
  obtain ⟨j,v⟩ := real_of_regular (realA h r) (fun O co => (reg O co).2)
  exact ⟨C,j,u,v⟩

theorem imaginary {F : Type} [Field F] (φ : ℝ →+* F) {c j : ℝ} {w : F}
    (hc : 0<c) (sq : w^2= -φ c) (y : ℝ) (eq : φ y=w*φ j) : j=0 := by
  have z : y^2+c*j^2=0 := by
    apply φ.injective
    rw [map_add,map_mul,map_pow,map_pow,eq,mul_pow,sq,map_zero]
    ring
  by_contra ne
  exact (show 0<y^2+c*j^2 by positivity).ne' z

theorem zero {F : Type} [Field F] [CharZero F] (φ : ℝ →+* F)
    {a b l K₀ ξ C j : ℝ} (ell : 0<a*b) {w x v y : F}
    (sq : w^2= -φ (a*b)) (ey : y= -w*φ j/(2*x)^2)
    (cases : (x=w ∧ y=Bound0y.full (φ a) (φ l) (φ K₀) (φ ξ) w (φ C)) ∨
      (2*x=w ∧ φ C=2*φ a*(φ l-2*v) ∧ y=Bound0y.half (φ a) (φ l) (φ K₀) (φ ξ) w v)) :
    j=0 := by
  have nw : w≠0 := fun z => ((map_ne_zero φ).mpr ell.ne')
    (neg_eq_zero.mp (by rw [←sq,z,zero_pow (by decide)]))
  rcases cases with ⟨rfl,h⟩|⟨x2,c,h⟩
  · have z := (eq_div_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero nw))).mp ey
    rw [h,Bound0y.full,mul_pow,sq] at z
    apply imaginary φ ell sq
      (-((-2*K₀*a+(4-ξ)*C+6*a*l+l^2*(-(a*b)))/(8*(-(a*b))))*(2^2*(-(a*b))))
    simp only [map_mul,map_div₀,map_neg,map_add,map_sub,map_pow,map_ofNat]
    rw [map_mul] at z
    linear_combination -z
  have na := (map_ne_zero φ).mpr (left_ne_zero_of_mul ell.ne')
  have vv : v=φ ((l-C/(2*a))/2) := by
    rw [map_div₀,map_sub,map_div₀,map_mul,map_ofNat,c,mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero na)]
    ring
  let V := (l-C/(2*a))/2
  have z := (eq_div_iff (pow_ne_zero 2 (show 2*x≠0 by rwa [x2]))).mp ey
  rw [h,Bound0y.half,x2,vv,show w^4=(w^2)^2 by ring,sq,map_mul] at z
  apply imaginary φ ell sq
    (((K₀*a+2*a*l*ξ-8*a*l-4*a*V*ξ+10*a*V-4*l*V*(-(a*b))+4*V^2*(-(a*b))+(-(a*b))^2)
      /(2*(-(a*b))))*(-(a*b)))
  simp only [map_mul,map_div₀,map_neg,map_add,map_sub,map_pow,map_ofNat]
  dsimp only [V]
  simp only [map_mul,map_div₀,map_sub,map_ofNat] at z ⊢
  linear_combination -z

end QSR.Integration.Ord.AxisField.Lower.BoundedGn
