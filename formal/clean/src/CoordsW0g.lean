import DerivW0g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {μ t d : K} {g : Gauge0g O t d}
variable {k₀ s β γ : ℂ} {X l : ResidueField O}

def shearC0g (a b lam k₀ : ℂ) := a*lam/k₀^2-a^2/k₀^4-a*b
def center0g (a lam k₀ : ℂ) := a*lam/(2*k₀^2)-a^2/k₀^4
def drift0g (a b lam k₀ : ℂ) := 2*center0g a lam k₀-shearC0g a b lam k₀

theorem jetT0g (hk : algebraMap ℂ K k₀ = k h) (ht : t=(W h)⁻¹)
    (ju : Jet0g g 1 (U h) s β γ X) :
    Jet0g g 0 (δ t) 1 (2*s) (2*β-shearC0g m.a m.b m.lam k₀) 0 := by
  let C := shearC0g m.a m.b m.lam k₀
  have nw : W h ≠ 0 := by
    intro e
    exact g.nt (by rw [ht,e,inv_zero])
  have dw : δ (W h) = algebraMap ℂ K C - W h ^ 2 - 2*U h := by
    dsimp only [C,shearC0g]
    simp only [map_sub,map_div₀,map_pow,map_mul,hk]
    linear_combination shear_law h
  have dt : δ t = 1+2*(U h*t^2)-algebraMap ℂ K C*t^2 := by
    rw [ht,Derivation.leibniz_inv,smul_eq_mul,dw]
    field_simp [nw]
    ring
  have v : Jet0g g 0 (U h*t^2) 0 s β 0 := by
    unfold Jet0g
    rw [pow_zero,mul_one]
    exact ju.raise
  have c : Jet0g g 0 (algebraMap ℂ K C*t^2) 0 0 C 0 := by
    unfold Jet0g
    rw [pow_zero,mul_one]
    exact (Jet0g.cst g C).raise.raise
  have j1 : Jet0g g 0 (1:K) 1 0 0 0 := by simpa only [map_one] using Jet0g.cst g 1
  have j2 : Jet0g g 0 (2:K) 2 0 0 0 := by simpa only [map_ofNat] using Jet0g.cst g 2
  rw [dt]
  convert (j1.add (j2.mul v)).sub c using 1 <;> (try dsimp only [C]) <;> ring

theorem jetCoords0g (hk : algebraMap ℂ K k₀ = k h) (ht : t=(W h)⁻¹)
    (clock : Clock0b h O μ (-1)) (rt : Reduces O (μ/t) (-1))
    (md : d ∈ intrinsic h) (rate : Reduces O (t*δ d/d) l)
    (ju : Jet0g g 1 (U h) s β γ X) :
    let D := 2*β-shearC0g m.a m.b m.lam k₀
    Jet0g g 2 (δ (U h)) (-s) (-2*s^2) (γ-D*s) ((l-1)*X) ∧
    Jet0g g 3 (δ (δ (U h))) (2*s) (6*s^2) (2*D*s+4*s^3) ((l-2)*((l-1)*X)) ∧
    Jet0g g 4 (δ (δ (δ (U h)))) (-6*s) (-24*s^2) (-8*D*s-28*s^3)
      ((l-3)*((l-2)*((l-1)*X))) := by
  intro D
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun n _ => seeds δ _ _ n)
  have mu := lo (first_coords h).2.2.1
  have mv := intrinsic_stable h _ mu
  have mz := intrinsic_stable h _ mv
  have mt : t ∈ intrinsic h := by rw [ht];exact inv_mem (lo (first_coords h).2.1)
  have pt := jetT0g h hk ht ju
  have jv : Jet0g g 2 (δ (U h)) (-s) (-2*s^2) (γ-D*s) ((l-1)*X) := by
    convert ju.next clock mt rt md mu rate pt using 1 <;> push_cast <;> ring
  have jz : Jet0g g 3 (δ (δ (U h))) (2*s) (6*s^2) (2*D*s+4*s^3) ((l-2)*((l-1)*X)) := by
    convert jv.next clock mt rt md mv rate pt using 1 <;> push_cast <;> ring
  refine ⟨jv,jz,?_⟩
  convert jz.next clock mt rt md mz rate pt using 1 <;> push_cast <;> ring

end QSR.Integration.Ord.AxisField.Lower
