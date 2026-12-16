import ValueZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace FaceZ


variable {w x y d f : ResidueField O}

def Formula {F : Type} [Field F] (c w x y : F) : Prop :=
  13*w*y=c+5*w^2 ∧
  26*w*(7*w^2+4*c)*x=252*w^4+171*c*w^2+60*c^2

theorem solve (r : Remaining) (rows : FieldRows h r)
    {s t : K} (g : Box O s t 2 (symbolW0q h r)) (eq : s^2*t*torque h=1)
    (tng : TangentT1 h O) (qs : Reduces O (δ (W h)+q68 h+W h^2) 0)
    (rw : Reduces O (W h) w) (rx : Reduces O (X h) x)
    (ry : Reduces O (speed h) y) (rf : Reduces O (δ (speed h)) f) :
    Formula (constant h g.co) w x y := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  let c := constant h g.co
  obtain ⟨p,q⟩ := superValue r rows g eq rw rx ry rf
  have a : 13*w*y=c+5*w^2 := by linear_combination q/2
  have reg : ∀ z∈intrinsic h, δ z/z∈O := fun z hz => by
    simpa only [one_mul] using tng.2.2.1 z hz
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have dy : DiffPair68 (intrinsic h) δ O y f := ⟨speed h,
    div_mem (intrinsic_stable h _ (torsion_mem h)) (torsion_mem h),ry,rf⟩
  have dc : DiffPair68 (intrinsic h) δ O c 0 := by
    refine ⟨q68 h,mul_mem ((intrinsic h).algebraMap_mem _) ((intrinsic h).algebraMap_mem _),cp h g.co,?_⟩
    rw [q68,Derivation.leibniz,Derivation.map_algebraMap,Derivation.map_algebraMap,
      smul_zero,smul_zero,add_zero]
    exact Reduces.zero O
  have dw : DiffPair68 (intrinsic h) δ O w (-c-w^2) := by
    refine ⟨_,l (first_coords h).2.1,rw,?_⟩
    have b := (qs.sub (rw.pow 2)).sub (cp h g.co)
    rw [add_sub_cancel_right,add_sub_cancel_right] at b
    convert b using 1
    dsimp only [c]
    ring
  have n := DiffPair68.num (intrinsic h) δ O
  have a1 := (((n 13).mul dw).mul dy).sub (dc.add ((n 5).mul dw.square))
  simp only [Nat.cast_ofNat] at a1
  have d1 := a1.vanish reg (sub_eq_zero.mpr a)
  have d0 : 13*(-c-w^2)*y+13*w*f-10*w*(-c-w^2)=0 := by linear_combination d1
  refine ⟨a,?_⟩
  change 4*w*x-4*w^2+2*c+8*(f+y^2)+(20*w-16*x)*y+8*y^2=0 at p
  change 26*w*(7*w^2+4*c)*x=252*w^4+171*c*w^2+60*c^2
  linear_combination (-169*w^2/2)*p + 52*w*d0 + (60*c+222*w^2-104*w*x+104*w*y)*a

theorem independent {F : Type} [Field F] [Algebra ℂ F] [CharZero F] {c : ℂ}
    (nc : c ≠ 0) {w x y : F} (tr : Transcendental ℂ w)
    (eq : Formula (algebraMap ℂ F c) w x y)
    (A B : ℂ) (rel : algebraMap ℂ F A*x+algebraMap ℂ F B*y=0) :
    A=0 ∧ B=0 := by
  have z : algebraMap ℂ F (252*A+70*B)*(w^2)^2+
      algebraMap ℂ F ((171*A+54*B)*c)*(w^2)+algebraMap ℂ F ((60*A+8*B)*c^2)=0 := by
    simp only [map_add,map_mul,map_pow,map_ofNat]
    linear_combination 26*w*(7*w^2+4*algebraMap ℂ F c)*rel - algebraMap ℂ F A*eq.2 - 2*algebraMap ℂ F B*(7*w^2+4*algebraMap ℂ F c)*eq.1
  obtain ⟨u,_,v⟩ := quadTransN1r (tr.pow (by decide : 0<2)) z
  have l := (mul_eq_zero.mp v).resolve_right (pow_ne_zero 2 nc)
  constructor
  · linear_combination (-8/2184)*u + (70/2184)*l
  · linear_combination (60/2184)*u - (252/2184)*l


end FaceZ
end QSR.Integration.Ord.AxisField.Lower
