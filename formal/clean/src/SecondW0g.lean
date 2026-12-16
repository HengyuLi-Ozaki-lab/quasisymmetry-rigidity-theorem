import SolveW0g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} {μ t : K} {k₀ s : ℂ}

theorem second0g (rows : FieldRows h r) (hk : algebraMap ℂ K k₀ = k h)
    (nk : k₀ ≠ 0) (ns : s ≠ 0) (rel : (m.a:ℂ)^2+k₀^4*s^2=0)
    (co : ConstantsIn O) (clock : Clock0b h O μ (-1))
    (ht : t=(W h)⁻¹) (nt : t ≠ 0) (st : Reduces O t 0)
    (rt : Reduces O (μ/t) (-1))
    (my : W h * (U h-algebraMap ℂ K s * W h-algebraMap ℂ K (center0g m.a m.lam k₀)) ∈ O) :
    Reduces O (W h * (U h-algebraMap ℂ K s * W h-algebraMap ℂ K (center0g m.a m.lam k₀)))
       (putConstant co (gamma0g r m.a m.b m.lam k₀ s)) ∧ profileG0g r m.a m.b m.lam k₀ s = 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have nw : W h ≠ 0 := fun z => nt (by rw [ht,z,inv_zero])
  have wt : W h*t=1 := by rw [ht,mul_inv_cancel₀ nw]
  let β := center0g m.a m.lam k₀
  let D := drift0g m.a m.b m.lam k₀
  let γ := gamma0g r m.a m.b m.lam k₀ s
  let Y := W h * (U h-algebraMap ℂ K s * W h-algebraMap ℂ K β)
  obtain ⟨X,ry⟩ : ∃ X, Reduces O Y X := ⟨_,Reduces.self (⟨Y,my⟩ : O)⟩
  have sd : Reduces O (t^2) 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have tiny : Reduces O (t^3/t^2) 0 := by
    rw [show t^3/t^2=t by field_simp [nt];ring]
    exact st
  let g : Gauge0g O t (t^2) := ⟨co,nt,pow_ne_zero _ nt,st,sd,tiny⟩
  have ju : Jet0g g 1 (U h) s β 0 X := by
    unfold Jet0g
    convert ry using 1
    dsimp only [Y]
    rw [map_zero,ht]
    field_simp [nw]; ring
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun n _ => seeds δ _ _ n)
  have mt : t ∈ intrinsic h := by rw [ht];exact inv_mem (lo (first_coords h).2.1)
  have rd : Reduces O (t^2/t^2) 1 := by rw [div_self (pow_ne_zero _ nt)];exact Reduces.one O
  have dt := (jetT0g h hk ht ju).lead
  rw [pow_zero,mul_one,map_one] at dt
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize 2
  have rate : Reduces O (t*δ (t^2)/t^2) 2 := by
    rw [Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,
      show 2-1=1 from rfl,pow_one]
    rw [show t*(2*(t*δ t))/t^2=2*δ t by field_simp [nt];ring]
    simpa only [mul_one] using two.mul dt
  obtain ⟨jv,jz,jj⟩ := jetCoords0g h hk ht clock rt (pow_mem mt 2) rate ju
  have p := (jetP0g h r rows hk wt rd ju jv jz).1
  have e := (jetH0g h r rows hk wt rd ju jv jz jj rel).1
  let A := putConstant co (m.a:ℂ)
  let S := putConstant co s
  let K₀ := putConstant co k₀
  have nk' : K₀ ≠ 0 := (map_ne_zero _).mpr nk
  have ns' : S ≠ 0 := (map_ne_zero _).mpr ns
  have eq : X = putConstant co γ := by
    change putConstant co (secondP0g (m:=m) r k₀ s β D 0) + 8*K₀^12*S*X*2*(2*2-5)*1=0 at p
    rw [compressP0g r nk rel,map_mul,map_mul,map_mul,map_ofNat,map_pow] at p
    apply mul_left_cancel₀ (show 16*K₀^12*S ≠ 0 from
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nk')) ns')
    linear_combination (norm := ring1!) -p
  rw [eq] at ry e
  refine ⟨ry,?_⟩
  have com := compressH0g r nk rel
  dsimp only at com
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have z : secondH0g (m:=m) r k₀ s β D 0 + 24*(m.a:ℂ)^2*k₀^12*γ*76=0 := by
    apply (putConstant co).injective
    rw [map_add,map_zero,map_mul,map_ofNat,map_mul,map_mul,map_mul,map_ofNat,map_pow,map_pow]
    change putConstant co (secondH0g (m:=m) r k₀ s β D 0) + 24*A^2*K₀^12*(putConstant co γ)*
      (2*2^3-31*2^2+74*2+36)*1=0 at e
    linear_combination (norm := ring1!) e
  rw [com] at z
  exact (mul_eq_zero.mp z).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) na) (pow_ne_zero _ nk)) ns)

end QSR.Integration.Ord.AxisField.Lower
