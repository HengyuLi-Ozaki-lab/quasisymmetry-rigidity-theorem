import RowHW0g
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
variable {O : ValuationSubring K} {μ t : K} {k₀ s β γ : ℂ}

theorem error0g (rows : FieldRows h r) (hk : algebraMap ℂ K k₀ = k h)
    (nk : k₀ ≠ 0) (ns : s ≠ 0) (rel : (m.a:ℂ)^2+k₀^4*s^2=0)
    (co : ConstantsIn O) (clock : Clock0b h O μ (-1))
    (ht : t=(W h)⁻¹) (nt : t ≠ 0) (st : Reduces O t 0)
    (rt : Reduces O (μ/t) (-1))
    (ry : Reduces O (W h * (U h-algebraMap ℂ K s * W h-algebraMap ℂ K β)) (putConstant co γ)) :
    W h*(W h * (U h-algebraMap ℂ K s * W h-algebraMap ℂ K β) - algebraMap ℂ K γ) ∈ O := by
  letI : CharZero (ResidueField O) := co.characteristic
  have nw : W h ≠ 0 := fun z => nt (by rw [ht,z,inv_zero])
  have wt : W h*t=1 := by rw [ht,mul_inv_cancel₀ nw]
  let d := U h*t-(algebraMap ℂ K s+algebraMap ℂ K β*t+algebraMap ℂ K γ*t^2)
  have diff : d/t^2 = W h * (U h-algebraMap ℂ K s * W h-algebraMap ℂ K β) - algebraMap ℂ K γ := by
    dsimp only [d]
    rw [ht]
    field_simp [nw]; ring
  have small : Reduces O (d/t^2) 0 := by
    rw [diff]
    simpa only [sub_self] using ry.sub (co.specialize γ)
  rw [←diff,show W h*(d/t^2)=d/t^3 by rw [ht]; field_simp [nw];ring]
  by_contra out
  have nd : d ≠ 0 := fun z => out (by rw [z,zero_div];exact O.zero_mem)
  obtain ⟨p,inv,_,red⟩ := pole_inverse out
  have tiny : Reduces O (t^3/d) 0 := ⟨p,by rw [eq_inv_of_mul_eq_one_left inv,inv_div],red⟩
  have sd := small.mul (st.pow 2)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ nt),zero_mul] at sd
  let g : Gauge0g O t d := ⟨co,nt,nd,st,sd,tiny⟩
  have ju : Jet0g g 1 (U h) s β γ 1 := by
    unfold Jet0g
    rw [pow_one]
    change Reduces O (d/d) 1
    rw [div_self nd];exact Reduces.one O
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun n _ => seeds δ _ _ n)
  have mt : t ∈ intrinsic h := by rw [ht];exact inv_mem (lo (first_coords h).2.1)
  have md : d ∈ intrinsic h := sub_mem (mul_mem (lo (first_coords h).2.2.1) mt)
    (add_mem (add_mem ((intrinsic h).algebraMap_mem s) (mul_mem ((intrinsic h).algebraMap_mem β) mt))
      (mul_mem ((intrinsic h).algebraMap_mem γ) (pow_mem mt 2)))
  obtain ⟨l,rate⟩ : ∃ l, Reduces O (t*δ d/d) l := by
    have log : ∃ l, Reduces O (μ*δ d/d) l := ⟨_,Reduces.self (⟨_,clock.log _ md⟩ : O)⟩
    obtain ⟨q,rq⟩ := log
    refine ⟨q/(-1),?_⟩
    convert rq.div rt (neg_ne_zero.mpr one_ne_zero) using 1
    field_simp [clock.ne,nt,nd] <;> ring
  obtain ⟨jv,jz,jj⟩ := jetCoords0g h hk ht clock rt md rate ju
  have p := (jetP0g h r rows hk wt small ju jv jz).2 rfl
  have e := (jetH0g h r rows hk wt small ju jv jz jj rel).2 rfl
  let A := putConstant g.co (m.a:ℂ)
  let S := putConstant g.co s
  let K₀ := putConstant g.co k₀
  have na : A ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nk' : K₀ ≠ 0 := (map_ne_zero _).mpr nk
  have ns' : S ≠ 0 := (map_ne_zero _).mpr ns
  rw [mul_one, mul_assoc _ l] at p
  rw [mul_one] at e
  exact indices0g
    ((mul_eq_zero.mp p).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nk')) ns'))
    ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ na)) (pow_ne_zero _ nk')))

end QSR.Integration.Ord.AxisField.Lower
