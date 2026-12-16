import LiftAA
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
namespace LiftAA
open FaceZ



inductive Built (h : Ready u m) : K → Prop where
  | coef {x : K} : x ∈ FW1g h → Built h x
  | u : Built h (uA h)
  | v : Built h (vA h)
  | x (n : ℕ) : Built h (δ^[n] (X h))
  | y (n : ℕ) : Built h (δ^[n] (speed h))
  | add {x y : K} : Built h x → Built h y → Built h (x+y)
  | mul {x y : K} : Built h x → Built h y → Built h (x*y)
  | neg {x : K} : Built h x → Built h (-x)

noncomputable def ringA (h : Ready u m) : Subring K where
  carrier := {x | Built h x}
  one_mem' := .coef (one_mem _)
  zero_mem' := .coef (zero_mem _)
  add_mem' := .add
  mul_mem' := .mul
  neg_mem' := .neg

theorem lo (h : Ready u m) : ∀ x ∈ FW1g h, x ∈ ringA h := fun _ m => Built.coef m
theorem memW (h : Ready u m) : W h ∈ FW1g h :=
  IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1))
theorem memU (h : Ready u m) : uA h ∈ ringA h := Built.u
theorem memV (h : Ready u m) : vA h ∈ ringA h := Built.v
theorem memX (h : Ready u m) : X h ∈ ringA h := Built.x 0
theorem memY (h : Ready u m) : speed h ∈ ringA h := Built.y 0
theorem memC (h : Ready u m) (z : ℂ) : algebraMap ℂ K z ∈ ringA h :=
  lo h _ ((FW1g h).algebraMap_mem _)
theorem memQ (h : Ready u m) : q68 h ∈ FW1g h :=
  mul_mem ((FW1g h).algebraMap_mem _) ((FW1g h).algebraMap_mem _)

theorem hi (g : TangentT1 h O) (base : ∀ z ∈ FW1g h,z∈O)
    (su : Reduces O (uA h) 0) (sv : Reduces O (vA h) 0) :
    ∀ z ∈ ringA h, z∈O := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mY : speed h∈intrinsic h := div_mem (intrinsic_stable h _ (torsion_mem h)) (torsion_mem h)
  have my : speed h∈O := by simpa only [one_mul] using g.2.2.1 _ (torsion_mem h)
  intro z hz
  change Built h z at hz
  induction hz with
  | coef a => exact base _ a
  | u => exact as_member su
  | v => exact as_member sv
  | x n => exact (g.2.2.2 _ (l (first_coords h).2.2.2) n).1 g.1
  | y n => exact (g.2.2.2 _ mY n).1 my
  | add _ _ a b => exact O.toSubring.add_mem a b
  | mul _ _ a b => exact O.toSubring.mul_mem a b
  | neg _ a => exact O.toSubring.neg_mem a

theorem du (nt : torque h≠0) : δ (uA h)=uA h*(speed h-2*X h) := by
  simpa only [ratio,pow_one,Nat.cast_one,Nat.cast_ofNat,one_mul] using derivative_ratio nt 1 2

theorem dv (nt : torque h≠0) : δ (vA h)=vA h*(2*(X h-speed h)) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  unfold vA X speed
  simp only [div_eq_mul_inv,Derivation.leibniz_inv,Derivation.leibniz,smul_eq_mul,pow_two]
  field_simp
  <;> ring

theorem dw (nt : torque h≠0) :
    δ (W h) = -q68 h - W h^2 + uA h *
      (realInclusion m.a * realInclusion m.lam * (uA h*vA h) -
      (realInclusion m.a)^2*uA h^3*vA h^2-2*realInclusion m.a) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  rw [eq_sub_of_add_eq (eq_sub_of_add_eq (shear_law h))]
  have e : ((k h)⁻¹)^2 = uA h ^ 2 * vA h := by
    unfold uA vA
    field_simp
    ring
  have e2 : U h = realInclusion m.a * uA h := (mul_div_assoc _ _ _)
  rw [e2,div_eq_mul_inv,div_eq_mul_inv,←inv_pow,←inv_pow,show (k h)⁻¹^4 = ((k h)⁻¹^2)^2 by ring,e]
  change realInclusion m.a * realInclusion m.lam * _ - realInclusion m.a ^ 2 * _ - _ - _ - q68 h = _
  ring

theorem dWtail (h : Ready u m) :
    (realInclusion m.a * realInclusion m.lam * (uA h*vA h) -
      (realInclusion m.a)^2*uA h^3*vA h^2-2*realInclusion m.a) ∈ ringA h :=
  sub_mem (sub_mem (mul_mem (mul_mem (memC h _) (memC h _)) (mul_mem (memU h) (memV h)))
    (mul_mem (mul_mem (pow_mem (memC h _) 2) (pow_mem (memU h) 3)) (pow_mem (memV h) 2)))
    (mul_mem (show (2:K) ∈ ringA h from natCast_mem _ 2) (memC h _))

theorem stable (nt : torque h≠0) : ∀ z∈ringA h, δ z ∈ ringA h := by
  have lc := lo h
  have mw : δ (W h) ∈ ringA h := by
    rw [dw nt]
    exact add_mem (lc _ (sub_mem (neg_mem (memQ h)) (pow_mem (memW h) 2)))
        (mul_mem (memU h) (dWtail h))
  have m2 : (2:K)∈ringA h := natCast_mem _ 2
  intro z hz
  change Built h z at hz
  induction hz with
  | coef a =>
    refine IntermediateField.adjoin_induction ℂ (p:=fun z _ => δ z∈ringA h) ?_ ?_ ?_ ?_ ?_ a
    · rintro _ ⟨i,rfl⟩;fin_cases i;exact mw
    · intro a;rw [Derivation.map_algebraMap];exact zero_mem _
    · intro x y _ _ dx dy;rw [map_add];exact add_mem dx dy
    · intro x mx dx
      rw [Derivation.leibniz_inv,smul_eq_mul,neg_mul]
      exact neg_mem (mul_mem (pow_mem (lc _ (inv_mem mx)) 2) dx)
    · intro x y mx my dx dy
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact add_mem (mul_mem (lc _ mx) dy) (mul_mem (lc _ my) dx)
  | u =>
    rw [du nt]
    exact mul_mem (memU h) (sub_mem (memY h) (mul_mem m2 (memX h)))
  | v =>
    rw [dv nt]
    exact mul_mem (memV h) (mul_mem m2 (sub_mem (memX h) (memY h)))
  | x n => have hx := Built.x (h:=h) (n+1);rw [Function.iterate_succ_apply'] at hx;exact hx
  | y n => have hy := Built.y (h:=h) (n+1);rw [Function.iterate_succ_apply'] at hy;exact hy
  | add _ _ a b => rw [map_add];exact add_mem a b
  | mul x y dx dy =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem ((ringA h).mul_mem x dy) ((ringA h).mul_mem y dx)
  | neg _ a => rw [map_neg];exact neg_mem a

end LiftAA
end QSR.Integration.Ord.AxisField.Lower
