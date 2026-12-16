import Clock0u
import Ratio0u
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0u
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack FaceZ Time0t Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 360000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {x y w : ResidueField O}

variable {co : ConstantsIn O}

theorem Base.values (d : Base h O co w) :
    ∃ x y, Reduces O (X h) x ∧ Reduces O (speed h) y ∧
      Reduces O (δ (X h)) 0 ∧ Reduces O (δ (speed h)) 0 := by
  have my : speed h∈O := by
    have t := d.tng.2.2.1 _ (torsion_mem h)
    rw [one_mul] at t
    exact t
  have mx := d.tng.1
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mY : speed h∈intrinsic h := div_mem (intrinsic_stable h _ (torsion_mem h)) (torsion_mem h)
  exact ⟨_,_,Reduces.self (⟨_,mx⟩:O),Reduces.self (⟨_,my⟩:O),
    d.still _ (l (first_coords h).2.2.2) mx,d.still _ mY my⟩

theorem derDiv {a b : K} (na : a≠0) (nb : b≠0) :
    δ (a/b)/(a/b) = δ a/a-δ b/b := by
  simp only [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul]
  field_simp
  ring

theorem Base.limit (d : Base h O co w) (r : Remaining) (rows : FieldRows h r) :
    torque h/k h ∈ O := by
  letI : CharZero (ResidueField O) := co.characteristic
  by_contra bad
  have nt : torque h ≠ 0 := by intro eh;rw [eh,zero_div] at bad;exact bad O.zero_mem
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  obtain ⟨e,l,_,s⟩ := pole_inverse bad
  have sm : Reduces O (torque h/k h)⁻¹ 0 := ⟨e,eq_inv_of_mul_eq_one_left l,s⟩
  rw [inv_div] at sm
  have sk : k h/torque h*(torque h/k h^2)*k h=1 := by field_simp;ring
  have tz : (k h/torque h)^2*(torque h/k h^2)*torque h=1 := by field_simp;ring
  obtain ⟨x,y,rx,ry,_,rf⟩ := d.values
  have b := FaceZ.physical r d.tng co (as_member d.shear) sm d.tm sk tz
  obtain ⟨f,g⟩ := superValue r rows b tz d.shear rx ry rf
  have mt := div_mem (intrinsic_jets h 0).1 (torsion_mem h)
  have rr : Reduces O (δ (k h/torque h)/(k h/torque h)) (x-y) := by
    rw [derDiv nk nt]
    exact rx.sub ry
  obtain ⟨a,pa,ra⟩ := d.strict mt (div_ne_zero nk nt) sm rr rx
  exact noFast d.nw d.sq f g a pa ra

def Slow (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (w : ResidueField O) : Prop :=
  ∃ (x y : ResidueField O) (a : ℚ), Reduces O (X h) x ∧ Reduces O (speed h) y ∧
    x≠0 ∧ 0<a ∧ a<1 ∧ y=(a:ResidueField O)*x ∧ Reduces O (label h r) 0 ∧
    y^2-(2*x-w)*y-4*w^2+12*w*x-8*x^2=0

theorem Base.slow (d : Base h O co w) (r : Remaining) (rows : FieldRows h r)
    (out : torque h∉O) (small : Reduces O (torque h/k h) 0) : Slow h r O w := by
  letI : CharZero (ResidueField O) := co.characteristic
  have nt : torque h≠0 := fun t=>out (t.symm ▸ O.zero_mem)
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  obtain ⟨e,l,_,s⟩ := pole_inverse out
  have st : Reduces O (torque h)⁻¹ 0 := ⟨e,eq_inv_of_mul_eq_one_left l,s⟩
  have sk : torque h/k h*(torque h)⁻¹*k h=1 := by field_simp;ring
  have tz : (torque h)⁻¹*torque h=1 := inv_mul_cancel₀ nt
  obtain ⟨x,y,rx,ry,rd,rf⟩ := d.values
  have b := FaceZ.physical r d.tng co (as_member d.shear) small st sk
    (q:=0) (by rw [pow_zero,one_mul,tz])
  obtain ⟨v,f⟩ := slowValue r rows b sk tz d.shear rx rd ry rf
  have eq : y^2-(2*x-w)*y-4*w^2+12*w*x-8*x^2=0 := by linear_combination f+2*d.sq
  have rr : Reduces O (δ (torque h/k h)/(torque h/k h)) (y-x) := by
    rw [derDiv nt nk]
    exact ry.sub rx
  have rs : Reduces O (δ ((torque h)⁻¹)/(torque h)⁻¹) (-y) := by
    have law : δ ((torque h)⁻¹)/(torque h)⁻¹= -speed h := by
      rw [Derivation.leibniz_inv,smul_eq_mul,speed]
      field_simp
      ring
    rw [law];exact ry.neg
  obtain ⟨a,pa,ra⟩ := d.strict (inv_mem (torsion_mem h)) (inv_ne_zero nt) st rs rx
  obtain ⟨b,pb,rb⟩ := d.strict (div_mem (torsion_mem h) (intrinsic_jets h 0).1)
    (div_ne_zero nt nk) small rr rx
  obtain ⟨nx,p₁,p₂,e⟩ := slowRate d.nw eq a b pa pb ra rb
  exact ⟨x,y,a,rx,ry,nx,p₁,p₂,e,v,eq⟩

end QSR.Integration.Ord.AxisField.Lower.Time0u
