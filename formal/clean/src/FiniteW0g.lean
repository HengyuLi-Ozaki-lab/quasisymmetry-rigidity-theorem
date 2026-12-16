import SpeedW0g
import FiniteRowW0g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} {μ t : K} {k₀ β : ℂ}

theorem finite0g (rows : FieldRows h r) (hk : algebraMap ℂ K k₀ = k h)
    (nk : k₀ ≠ 0) (pr : r.p₂ 1 = 0)
    (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O) (pole : j h ∉ O)
    (clock : Clock0b h O μ (-1)) (ht : t=(W h)⁻¹) (nt : t ≠ 0)
    (st : Reduces O t 0) (rt : Reduces O (μ/t) (-1))
    (ry : Reduces O (U h) (putConstant co β)) :
    W h^2*(U h-algebraMap ℂ K β) ∈ O := by
  letI : CharZero (ResidueField O) := co.characteristic
  have nw : W h ≠ 0 := fun z => nt (by rw [ht,z,inv_zero])
  have wt : W h*t=1 := by rw [ht,mul_inv_cancel₀ nw]
  let x := U h - algebraMap ℂ K β
  have sx : Reduces O x 0 := by simpa only [sub_self] using ry.sub (co.specialize β)
  let d := t*x
  have small : Reduces O (d/t) 0 := by dsimp only [d];rw [mul_div_cancel_left₀ _ nt];exact sx
  change W h^2*x ∈ O
  rw [show W h^2*x=x/t^2 by rw [ht];field_simp [nw];ring]
  by_contra out
  have nx : x ≠ 0 := fun z => out (by rw [z,zero_div];exact O.zero_mem)
  have nd : d ≠ 0 := mul_ne_zero nt nx
  obtain ⟨p,inv,_,red⟩ := pole_inverse out
  have tiny : Reduces O (t^3/d) 0 := by
    rw [show t^3/d=t^2/x by dsimp only [d];field_simp [nt,nx];ring]
    exact ⟨p,by rw [eq_inv_of_mul_eq_one_left inv,inv_div],red⟩
  have sd : Reduces O d 0 := by simpa only [mul_zero] using st.mul sx
  let g : Gauge0g O t d := ⟨co,nt,nd,st,sd,tiny⟩
  have ju : Jet0g g 1 (U h) 0 β 0 1 := by
    unfold Jet0g
    rw [pow_one,map_zero,zero_mul,zero_add,add_zero,
      show U h*t-algebraMap ℂ K β*t=d by dsimp only [d,x];ring,div_self nd]
    exact Reduces.one O
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun n _ => seeds δ _ _ n)
  have mt : t ∈ intrinsic h := by rw [ht];exact inv_mem (lo (first_coords h).2.1)
  have mx : x ∈ intrinsic h := sub_mem (lo (first_coords h).2.2.1) ((intrinsic h).algebraMap_mem β)
  have md : d ∈ intrinsic h := mul_mem mt mx
  have dt := (jetT0g h hk ht ju).lead
  rw [pow_zero,mul_one,map_one] at dt
  obtain ⟨l,rq⟩ : ∃ l, Reduces O (μ*δ x/x) (-l) := by
    have log : ∃ l, Reduces O (μ*δ x/x) l := ⟨_,Reduces.self (⟨_,clock.log _ mx⟩ : O)⟩
    obtain ⟨q,rq⟩ := log
    exact ⟨-q,by rw [neg_neg];exact rq⟩
  have rate : Reduces O (t*δ d/d) (l+1) := by
    have v := (rq.div rt (neg_ne_zero.mpr one_ne_zero)).add dt
    rw [neg_div_neg_eq,div_one] at v
    convert v using 1
    dsimp only [d]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    field_simp [clock.ne,nt,nx]
    ring
  obtain ⟨jv,jz,jj⟩ := jetCoords0g h hk ht clock rt md rate ju
  simp only [zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),neg_zero,
    mul_zero,add_zero,sub_zero,zero_sub,mul_one,add_sub_cancel_right,
    show l+1-2=l-1 by ring,show l+1-3=l-2 by ring] at jv jz jj
  exact speeds0g h l2 f rank co pole clock rt nt mt mx dt sx out rq
    (finiteRow0g h r rows hk nk wt small ju jv jz jj pr)

end QSR.Integration.Ord.AxisField.Lower
