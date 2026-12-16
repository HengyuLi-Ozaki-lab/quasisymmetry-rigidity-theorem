import ScaleTL
import FinalTK
import ClockTF
import FlightTF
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
namespace CommonTL
open FaceZ





open CommonTF (Clock frame_x)
open CommonTB EndW0r Time0s Time0t Bound0y
variable {E ρ η : K} {R Z T : ResidueField O} {χ t : ℂ} {r : Remaining}

variable {x : K}
theorem adapt (g : ClockW0j h O x 1)
    (me : E∈intrinsic h) (ne : E≠0)
    (r : Reduces O (x/E) (-1)) (de : Reduces O (δ E) 1) :
    Clock h O E := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have nx := g.ne
  have w := (Reduces.one O).div r (neg_ne_zero.mpr one_ne_zero)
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
  exact ⟨q,hq,by linear_combination h⟩

theorem liftRoot (co : ConstantsIn O) (x : ResidueField O) (u : ℂ) (s : x^2=putConstant co u) :
    ∃ y : ℂ, x=putConstant co y := by
  obtain ⟨y,p⟩ := IsAlgClosed.exists_pow_nat_eq u (n:=2) (by decide)
  rw [←p,map_pow] at s
  have h : (x-putConstant co y)*(x+putConstant co y)=0 := by linear_combination s
  rcases mul_eq_zero.mp h with h|h
  · exact ⟨y,sub_eq_zero.mp h⟩
  exact ⟨-y,by rw [map_neg];exact eq_neg_of_add_eq_zero_left h⟩


def Chart {F : Type} [Field F] (χ t X : F) : Prop :=
  (χ= -9 ∧ t=0 ∧ X=52/9) ∨ (χ=583/5 ∧ t=0 ∧ X= -7796/583) ∨
    (χ= -57904/3711 ∧ t^2= -119795/3711 ∧ X= -169/2)

theorem chart {F : Type} [Field F] [CharZero F] {Z T x y : F}
    (k : CommonTK.Choice 1 Z T) (c : CommonTD.Cases 1 Z T x y) :
    Z≠0 ∧ Chart ((-1/Z)^2) (-1/Z*T) x := by
  have nz : Z≠0 := by
    intro z
    rcases k with ⟨_,⟨_,v⟩|⟨_,v⟩|⟨_,v,_⟩⟩ <;> rw [z] at v <;> norm_num at v
  obtain ⟨_,_,data⟩ := c.resolve_right (fun v => nz v.2.1)
  refine ⟨nz,?_⟩
  rcases k with ⟨_,⟨z,v⟩|⟨z,v⟩|⟨n,v,e⟩⟩
  · obtain ⟨_,u,_⟩ := data.resolve_right (fun v => v.1 z)
    left
    rw [v] at u
    rw [div_pow,v,z,mul_zero] 
    norm_num
    linear_combination u
  · obtain ⟨_,u,_⟩ := data.resolve_right (fun v => v.1 z)
    right;left
    rw [v] at u
    rw [div_pow,v,z,mul_zero]
    norm_num
    linear_combination u
  obtain ⟨_,_,u,_⟩ := data.resolve_left (fun v => n v.1)
  right;right
  rw [v] at e
  rw [mul_pow,div_pow,v]
  norm_num
  constructor
  · linear_combination (3619/3711)*e
  linear_combination u/2

theorem liftChart (co : ConstantsIn O) {z v : ResidueField O} (x : ℂ)
    (c : Chart z v (putConstant co x)) :
    ∃ χ t : ℂ, z=putConstant co χ ∧ v=putConstant co t ∧ Chart χ t x := by
  letI : CharZero (ResidueField O) := co.characteristic
  rcases c with ⟨rfl,rfl,u⟩|⟨rfl,rfl,u⟩|⟨rfl,st,u⟩
  · refine ⟨-9,0,by rw [map_neg,map_ofNat],(map_zero _).symm,Or.inl ⟨rfl,rfl,?_⟩⟩
    apply (putConstant co).injective
    rwa [map_div₀,map_ofNat,map_ofNat]
  · refine ⟨583/5,0,by rw [map_div₀,map_ofNat,map_ofNat],(map_zero _).symm,
      Or.inr (Or.inl ⟨rfl,rfl,?_⟩)⟩
    apply (putConstant co).injective
    rwa [map_div₀,map_neg,map_ofNat,map_ofNat]
  have g : v^2=putConstant co (-119795/3711) := by rwa [map_div₀,map_neg,map_ofNat,map_ofNat]
  obtain ⟨y,rfl⟩ := liftRoot co v _ g
  refine ⟨-57904/3711,y,by rw [map_div₀,map_neg,map_ofNat,map_ofNat],rfl,
    Or.inr (Or.inr ⟨rfl,?_,?_⟩)⟩
  · apply (putConstant co).injective
    rwa [map_pow]
  apply (putConstant co).injective
  rwa [map_div₀,map_neg,map_ofNat,map_ofNat]

noncomputable def eps (h : Ready u m) := (W h)⁻¹

structure Scene (h : Ready u m) (r : Remaining) (O : ValuationSubring K) (χ t : ℂ) :
    Prop where
  co : ConstantsIn O
  part : eps h*W h=1
  clock : Clock h O (eps h)
  spot : Spot h O (eps h)
  rem : (δ (eps h)-1)/eps h^2∈O
  rx : Reduces O (eps h*X h) (-1)
  ru : Reduces O (eps h^2*k h^2) (putConstant co χ)
  rt : Reduces O (eps h*torque h) (putConstant co t)
  law : Chart χ t (tag m r:ℂ)

theorem epsilon (g : ClockW0j h O η 1)
    (rw : Reduces O (η*W h) (-1))
    (rt : Reduces O ((k h)⁻¹*torque h) T) :
    eps h*W h=1 ∧ Clock h O (eps h) ∧ (δ (eps h)-1)/eps h^2∈O ∧
      Reduces O (eps h*X h) (-1) := by
  have nw : W h≠0 := by
    intro nw
    rw [nw,mul_zero] at rw
    exact neg_ne_zero.mpr one_ne_zero (rw.unique (Reduces.zero O))
  have ne : eps h≠0 := inv_ne_zero nw
  have me : eps h∈intrinsic h := by
    have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    exact inv_mem (l (first_coords h).2.1)
  have eq : eps h*W h=1 := inv_mul_cancel₀ nw
  have y : Reduces O (η/eps h) (-1) := by rw [eps,div_inv_eq_mul];exact rw
  have v := (Reduces.one O).div y (neg_ne_zero.mpr one_ne_zero)
  rw [one_div,inv_div,one_div,inv_neg,inv_one] at v
  have small := smulW1f g.te (as_member v)
  rw [mul_div_cancel₀ _ g.ne] at small
  let a := realInclusion m.a
  let l := realInclusion m.lam
  let k₁ := (k h)⁻¹
  let D := q68 h-a*l*k₁^2+a^2*k₁^4+2*a*(k₁*torque h)*k₁
  have layer : D∈O := by
    have ia : a∈O := g.co (m.a:ℂ)
    have il : l∈O := g.co (m.lam:ℂ)
    have ik : k₁∈O := as_member g.st
    have two : (2:K)∈O := by simpa only [Nat.cast_ofNat] using natCast_mem O.toSubring 2
    exact O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.sub_mem (Spectrum0x.c_mem h g.co)
      (O.toSubring.mul_mem (O.toSubring.mul_mem ia il) (O.pow_mem ik 2)))
      (O.toSubring.mul_mem (O.pow_mem ia 2) (O.pow_mem ik 4)))
      (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem two ia) (as_member rt)) ik)
  have law : δ (W h)+q68 h+W h^2=a*l/k h^2-a^2/k h^4-2*(a*torque h/k h^2) := shear_law h
  have f : δ (eps h)-1=eps h^2*D := by
    rw [eps,Derivation.leibniz_inv,smul_eq_mul]
    dsimp only [D,k₁,eps] at *
    simp only [div_eq_mul_inv,←inv_pow] at law
    linear_combination -(W h)⁻¹^2*law+((W h)⁻¹*W h+1)*eq
  have se := small.pow 2
  rw [zero_pow (by decide : 2≠0)] at se
  have de := (smulW1f se layer).add (Reduces.one O)
  rw [←f,sub_add_cancel,zero_add] at de
  refine ⟨eq,adapt g me ne y de,?_,?_⟩
  · rw [f,mul_div_cancel_left₀ _ (pow_ne_zero _ ne)]
    exact layer
  convert v using 1
  rw [eq_div_iff g.ne,mul_assoc,mul_comm (X h),g.one,mul_one]

theorem scene (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (kout : k h∉O) (wout : W h∉O) (ix : X h/k h∈O) :
    ∃ χ t : ℂ, Scene h r O χ t := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨_,R,Z,T,g,rw,rz,rt,ch,cas⟩ := CommonTK.actual r rows ends co kout wout ix
  obtain rfl := ch.1
  obtain ⟨nz,q⟩ := chart ch cas
  obtain ⟨χ,t,cx,ct,w⟩ := liftChart co _ q
  obtain ⟨part,clock,rem,rx⟩ := epsilon g rw rt
  have nu : k h≠0 := inc_ne (curvature_nonzero h)
  have ru := rx.div rz nz
  have nx := right_ne_zero_of_mul_eq_one g.one
  rw [show eps h*X h/(X h/k h)=eps h*k h by field_simp;ring] at ru
  refine ⟨χ,t,co,part,clock,locate g rw rz nz rt part,rem,rx,?_,?_,w⟩
  · have u := ru.pow 2
    rwa [mul_pow,cx] at u
  have v := ru.mul rt
  rw [ct,mul_assoc,←mul_assoc (k h),mul_inv_cancel₀ nu,one_mul] at v
  exact v

end CommonTL
end QSR.Integration.Ord.AxisField.Lower
