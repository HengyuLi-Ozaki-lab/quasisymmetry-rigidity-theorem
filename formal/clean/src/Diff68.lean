import DiffPair68
import JetsLaw68

/-! Lift A, DA and R separately before differentiating. Since each lift
is in the intrinsic field, its derivative is small whenever it is small. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

theorem diff_relations68 {F : Type} [Field F] [Algebra ℂ F] {M : IntermediateField ℂ F}
    {D : Derivation ℂ F F} {O : ValuationSubring F}
    {c w u x y dx dy ddy : ResidueField O}
    (reg : ∀ z ∈ M, D z / z ∈ O)
    (pc : DiffPair68 M D O c 0) (pw : DiffPair68 M D O w (-c-2*u-w^2))
    (pu : DiffPair68 M D O u (u*(y-2*x))) (px : DiffPair68 M D O x dx)
    (py : DiffPair68 M D O y dy) (pd : DiffPair68 M D O dy ddy)
    (a : A68 c w u x y dx dy ddy = 0) (r : R68 c w u x y dx dy ddy = 0) :
    DA68 c w u x y dx dy ddy = 0 ∧ DDA68 c w u x y dx dy ddy = 0 ∧
      DR68 c w u x y dx dy ddy = 0 := by
  have lit := DiffPair68.num M D O
  have pA := ((pc.add ((lit 10).mul pu)).add ((lit 5).mul pw.square)).sub
    (((lit 13).mul pw).mul py)
  have pD := (((((((((lit 10).neg.mul pc).mul pw).add (((lit 13).mul pc).mul py)).sub
    (((lit 13).mul pd).mul pw)).sub (((lit 20).mul pu).mul pw)).sub
    (((lit 20).mul pu).mul px)).add (((lit 36).mul pu).mul py)).sub
    ((lit 10).mul pw.cube)).add (((lit 13).mul pw.square).mul py)
  have pR := ((((((pc.neg.sub ((lit 4).mul pd)).add ((lit 6).mul pu)).add
    ((lit 2).mul pw.square)).sub (((lit 2).mul pw).mul px)).sub
    (((lit 10).mul pw).mul py)).add (((lit 8).mul px).mul py)).sub
    ((lit 8).mul py.square)
  have da : DA68 c w u x y dx dy ddy = 0 := by
    convert pA.vanish reg a using 1
    unfold DA68
    ring
  refine ⟨da,?_,?_⟩
  · convert pD.vanish reg da using 1
    unfold DDA68
    ring
  · convert pR.vanish reg r using 1
    unfold DR68
    ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem diff68 (h : Ready u m) {O : ValuationSubring K}
    (co : ConstantsIn O) (small : Reduces O (k h)⁻¹ 0)
    (reg : ∀ z ∈ intrinsic h, δ z / z ∈ O)
    {w v x y dx dy ddy : ResidueField O}
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (hx : Reduces O (X h) x) (hy : Reduces O (y68 h) y)
    (hdx : Reduces O (δ (X h)) dx) (hdy : Reduces O (δ (y68 h)) dy)
    (hddy : Reduces O (δ (δ (y68 h))) ddy) :
    let c := putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ)
    A68 c w v x y dx dy ddy = 0 → R68 c w v x y dx dy ddy = 0 →
      DA68 c w v x y dx dy ddy = 0 ∧ DDA68 c w v x y dx dy ddy = 0 ∧
      DR68 c w v x y dx dy ddy = 0 := by
  intro c
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mw : W h ∈ intrinsic h := l (first_coords h).2.1
  have mu : U h ∈ intrinsic h := l (first_coords h).2.2.1
  obtain ⟨mx,my,_⟩ := regular_xy68 h reg
  have q : q68 h ∈ intrinsic h :=
    mul_mem ((intrinsic h).algebraMap_mem _) ((intrinsic h).algebraMap_mem _)
  have rc : Reduces O (q68 h) c := (co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ))
  have cq : δ (q68 h) = 0 := by
    rw [q68,Derivation.leibniz,Derivation.map_algebraMap,Derivation.map_algebraMap,
      smul_zero,smul_zero,add_zero]
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have ru : Reduces O (δ (U h)) (v*(y-2*x)) := by
    rw [du68]
    exact hu.mul (hy.sub (two.mul hx))
  have rw' : Reduces O (δ (W h)) (-c-2*v-w^2) := by
    have er : Reduces O (error68 h) 0 := error_small68 h co small reg 0
    have rr := ((er.sub (two.mul hu)).sub rc).sub (hw.pow 2)
    rw [error68,add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right] at rr
    convert rr using 1
    ring
  exact diff_relations68 reg ⟨q68 h,q,rc,cq.symm ▸ Reduces.zero O⟩
    ⟨_,mw,hw,rw'⟩ ⟨_,mu,hu,ru⟩ ⟨_,mx,hx,hdx⟩ ⟨_,my,hy,hdy⟩
    ⟨_,intrinsic_stable h _ my,hdy,hddy⟩

end QSR.Integration.Ord.AxisField.Lower
