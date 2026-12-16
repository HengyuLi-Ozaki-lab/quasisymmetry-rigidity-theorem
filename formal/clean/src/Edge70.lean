import Transfer70
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {w v x y d e f : ResidueField O}
variable (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (η * X h) x) (hy : Reduces O (η * y68 h) y)
    (hd : Reduces O (η^2 * δ (X h)) d) (he : Reduces O (η^2 * δ (y68 h)) e)
    (hf : Reduces O (η^3 * δ (δ (X h))) f)

include g in
theorem xy70 : η * y68 h ∈ O ∧ η^2 * δ (X h) ∈ O ∧
    η^2 * δ (y68 h) ∈ O ∧ η^3 * δ (δ (X h)) ∈ O := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mu := l (first_coords h).2.2.1
  have mx := l (first_coords h).2.2.2
  have my : y68 h ∈ intrinsic h :=
    add_mem (div_mem (intrinsic_stable h _ mu) mu) (mul_mem (natCast_mem (intrinsic h) 2) mx)
  have mem : η * y68 h ∈ O := by
    have a := g.log _ mu
    have b := O.toSubring.mul_mem (show (2:K) ∈ O.toSubring from natCast_mem O.toSubring 2) g.x
    rw [y68,mul_add,← mul_div_assoc,mul_left_comm η 2]
    exact O.toSubring.add_mem a b
  refine ⟨mem,?_,?_,?_⟩
  · simpa only [← pow_succ',Function.iterate_one] using mult_jet70 h g mx g.x 1
  · simpa only [← pow_succ',Function.iterate_one] using mult_jet70 h g my mem 1
  · have a := mult_jet70 h g mx g.x 2
    rw [← pow_succ'] at a
    exact a

include co g hu hx hy in
theorem nonzero70 : x ≠ 0 ∨ y ≠ 0 := by
  by_contra! p
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have up : Reduces O (η * δ (U h)) (v*(y-2*x)) := by
    rw [du68]
    convert hu.mul (hy.sub (two.mul hx)) using 1
    ring
  rcases g.pivot with ⟨_,a⟩|⟨_,a⟩
  · rw [a,p.1] at hx
    exact zero_ne_one (hx.unique (Reduces.one O))
  rw [a,p.1,p.2,mul_zero,sub_zero,mul_zero] at up
  exact zero_ne_one (up.unique (Reduces.one O))

def Edge70 (O : ValuationSubring K) (c : ConstantsIn O) (η : K) (v : ResidueField O) :=
  ∃ x y d e f : ResidueField O,
    Reduces O (η*X h) x ∧ Reduces O (η*y68 h) y ∧
    Reduces O (η^2*δ (X h)) d ∧ Reduces O (η^2*δ (y68 h)) e ∧
    Reduces O (η^3*δ (δ (X h))) f ∧ (x ≠ 0 ∨ y ≠ 0) ∧
    ∃ (l : K) (α β : ResidueField O), l ≠ 0 ∧
      Reduces O ((k h)⁻¹^2/l) α ∧ Reduces O (η/l) β ∧
      ((l=η ∧ β=1) ∨ (l=(k h)⁻¹^2 ∧ α=1)) ∧
      β^2*v^2*(e-2*x*y+2*y^2) + α^2*(putConstant c (m.a:ℂ))^2*(x*f+d^2-2*x^2*d) = 0

include st g hw hu in
theorem edge70 (rows : FieldRows h r)
    (comp : η / ((k h)⁻¹)^2 ∈ O ∨ Reduces O (((k h)⁻¹)^2 / η) 0) :
    Edge70 h O co η v := by
  have datum (z : K) (m : z ∈ O) : ∃ a, Reduces O z a := ⟨_,Reduces.self (⟨z,m⟩ : O)⟩
  obtain ⟨my,md,me,mf⟩ := xy70 h g
  obtain ⟨x,hx⟩ := datum _ g.x
  obtain ⟨y,hy⟩ := datum _ my
  obtain ⟨d,hd⟩ := datum _ md
  obtain ⟨e,he⟩ := datum _ me
  obtain ⟨f,hf⟩ := datum _ mf
  refine ⟨x,y,d,e,f,hx,hy,hd,he,hf,nonzero70 h co g hu hx hy,?_⟩
  have eq := @transfer70 Ω B u Ψ m h r O η w v x y d e f co st g hw hu hx hy hd he hf rows
  rcases comp with m|z
  · have ne : (k h)⁻¹^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
    have t : Reduces O ((k h)⁻¹^2 / (k h)⁻¹^2) 1 := by rw [div_self ne];exact Reduces.one O
    obtain ⟨b,b'⟩ := datum _ m
    exact ⟨_,1,b,ne,t,b',.inr ⟨rfl,rfl⟩,eq ne t b'⟩
  · have t : Reduces O (η / η) 1 := by rw [div_self g.ne];exact Reduces.one O
    exact ⟨_,0,1,g.ne,z,t,.inl ⟨rfl,rfl⟩,eq g.ne z t⟩

def Projected70 : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
    Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧ Controlled67 h O ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Edge70 h O co η v

theorem measured_edge70 (rows : FieldRows h r)
    (f : Fiber δ (k h) (j h)) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) : Projected70 h := by
  obtain ⟨O,co,w,v,η,st,hw,hu,c,i,g,comp⟩ := measured_scale69 h r rows f mf rank
  exact ⟨O,co,w,v,η,st,hw,hu,c,i,g,edge70 h r co st g hw hu rows comp⟩

end QSR.Integration.Ord.AxisField.Lower
