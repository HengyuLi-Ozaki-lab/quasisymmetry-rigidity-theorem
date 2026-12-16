import DominantTF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {E s ρ x y z v : K} {d : ResidueField O}


variable {i χ : ℂ} {r : Remaining}


theorem adapt (g : ClockW0j h O x 2)
    (me : E∈intrinsic h) (ne : E≠0)
    (r : Reduces O (x/E) (-2)) (de : Reduces O (δ E) 1) :
    Clock h O E := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have nx := g.ne
  have w := (Reduces.one O).div r (neg_ne_zero.mpr two_ne_zero)
  rw [one_div,inv_div] at w
  have b := smulW1f g.te (as_member w)
  rw [mul_div_cancel₀ _ nx] at b
  refine ⟨g.co,me,b,ne,?_,?_,de,?_⟩
  · intro z mz
    convert O.toSubring.mul_mem (as_member w) (g.log z mz) using 1
    rw [←mul_div_assoc,←mul_assoc,div_mul_cancel₀ _ nx]
  · intro z mz iz
    have p := smulW1f (g.still _ mz iz) (as_member w)
    convert p using 1
    field_simp; ring
  intro z mz nz sz d dz
  have t := r.mul dz
  rw [show x/E*(E*δ z/z)=x*δ z/z by field_simp; ring] at t
  obtain ⟨q,hq,h⟩ := g.strict _ mz nz sz _ t
  exact ⟨q/2,by positivity,by push_cast;linear_combination h/2⟩

noncomputable def chi (m : Mark Ω B Ψ) (r : Remaining) : ℂ :=
  -2592*(m.a:ℂ)^4/(forceW0m m r:ℂ)
noncomputable def v0 (i χ : ℂ) := -5*i*χ/48

structure Local (h : Ready u m) (O : ValuationSubring K) (i χ : ℂ) : Prop where
  co : ConstantsIn O
  hi : i^2= -1
  nc : χ≠0
  nz : tilt h i≠0
  clock : Clock h O (eps h i)
  rem : (δ (eps h i)-1)/eps h i^2∈O
  rx : Reduces O (eps h i*X h) (putConstant co (-1/2))
  ru : Reduces O (eps h i*k h^2) (putConstant co χ)
  rv : Reduces O (shift h i) (putConstant co (v0 i χ))

theorem Local.part (g : Local h O i χ) : eps h i*tilt h i=1 := inv_mul_cancel₀ g.nz

theorem Local.ik (g : Local h O i χ) : ((k h)⁻¹)^2/eps h i∈O := by
  have q := (Reduces.one O).div g.ru ((map_ne_zero _).mpr g.nc)
  rw [one_div,mul_inv,←inv_pow,mul_comm,←div_eq_mul_inv] at q
  exact as_member q

theorem remainder (h : Ready u m) (hi : i^2= -1) (nz : tilt h i≠0) :
    δ (eps h i)-1=eps h i^2*(q68 h+2*realInclusion m.a*shift h i*(k h)⁻¹^2) := by
  have f := CommonTB.law h hi
  have t := inv_mul_cancel₀ nz
  unfold eps
  rw [Derivation.leibniz_inv,smul_eq_mul]
  linear_combination -(tilt h i)⁻¹^2*f+((tilt h i)⁻¹*tilt h i+1)*t

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
