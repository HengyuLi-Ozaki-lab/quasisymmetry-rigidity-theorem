import MotionTF
import SetupTF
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


theorem identity (h : Ready u m) (i χ : ℂ) :
    gap (eps h i) (du0 h i χ) =
      (δ (eps h i)-1)*(eps h i*k h^2)+2*dx0 h i*du0 h i χ+
      (2*turn χ*dx0 h i-du0 h i χ) := by
  have nt : turn (-1/2)= -1/2 := by rw [turn,map_div₀,map_neg,map_one,map_ofNat]
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=X h*k h := (div_mul_cancel₀ _ nk).symm
  have dc : δ (turn χ)=0 := Derivation.map_algebraMap _ _
  unfold gap act du0 dx0
  rw [map_sub,dc,sub_zero,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,
    nsmul_eq_mul,smul_eq_mul,pow_one,Nat.cast_ofNat,dk,nt]
  ring

theorem Local.formula (g : Local h O i χ) :
    δ (U₀ h)+2*mass h-U₀ h^2/turn χ =
      (eps h i*k h^2/turn χ)*((2*turn χ*dx0 h i-du0 h i χ)/eps h i^2)-
      2*turn i*realInclusion m.a := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=X h*k h := (div_mul_cancel₀ _ nk).symm
  have nt : turn (-1/2)= -1/2 := by rw [turn,map_div₀,map_neg,map_one,map_ofNat]
  have ne := g.clock.ne
  have nc : turn χ ≠ 0 := (map_ne_zero (algebraMap ℂ K)).mpr g.nc
  have v : W h=(eps h i)⁻¹-turn i*realInclusion m.a*(k h)⁻¹^2 := by
    rw [eps,inv_inv,CommonTB.tilt,add_sub_cancel_right]
  unfold U₀ mass dx0 du0
  rw [Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,pow_one,Nat.cast_ofNat,dk,nt,v]
  field_simp
  ring

theorem Local.bounded (g : Local h O i χ) (r : Remaining) (rows : FieldRows h r)
    (xi : Bound0y.tag m r= -31/2) :
    δ (U₀ h)+2*mass h-U₀ h^2/turn χ∈O := by
  obtain ⟨mx,mu,_,mg⟩ := g.small r rows xi
  have two : (2:K) ∈ O := by
    simpa only [Nat.cast_ofNat] using natCast_mem O.toSubring 2
  have y := as_member g.ru
  have c : (turn χ)⁻¹∈O := by
    rw [turn,←map_inv₀]
    exact g.co _
  have b : (2*turn χ*dx0 h i-du0 h i χ)/eps h i^2∈O := by
    have z := O.toSubring.sub_mem mg (O.toSubring.add_mem (O.toSubring.mul_mem g.rem y)
      (O.toSubring.mul_mem two (O.toSubring.mul_mem mx mu)))
    convert z using 1
    rw [identity]
    ring
  rw [g.formula,div_eq_mul_inv _ (turn χ)]
  exact O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.mul_mem y c) b)
    (O.toSubring.mul_mem (O.toSubring.mul_mem two (g.co i)) (g.co (m.a:ℂ)))

theorem regular (r : Remaining) (rows : FieldRows h r)
    (co : ConstantsIn O) (xi : Bound0y.tag m r= -31/2) (nf : forceW0m m r≠0)
    (g : CommonTC.Weak h r O co) :
    δ (U₀ h)+2*mass h-U₀ h^2/turn (chi m r)∈O := by
  obtain ⟨_,q⟩ := local_at r co nf g
  exact q.bounded r rows xi

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
