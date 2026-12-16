import PlaceZ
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


def Bound (h : Ready u m) (co : ConstantsIn O) (w : ResidueField O) : Prop :=
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  ∀ (n j : ℕ) (v : ResidueField O), Reduces O (ratio h n j) v →
    v≠0 → v ∈ IntermediateField.adjoin ℂ {w} → Balanced n j

theorem rational (co : ConstantsIn O) (tng : TangentT1 h O)
    (tw : Transcendental ℂ (W h)) (base : ∀ z ∈ FW1g h, z∈O)
    (qs : Reduces O (δ (W h)+q68 h+W h^2) 0)
    (nt : torque h≠0) {w x y : ResidueField O}
    (rw : Reduces O (W h) w) (rx : Reduces O (X h) x) (ry : Reduces O (speed h) y)
    (eq : Formula (constant h co) w x y) : Bound h co w := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  let c := constant h co
  have tr : Transcendental ℂ w := transN1r co tw base rw
  have nw : w ≠ 0 := by intro z;rw [z] at tr;exact tr isAlgebraic_zero
  have nc : (m.a:ℂ)*(m.b:ℂ) ≠ 0 := by
    rw [←Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr m.laws.elliptic.ne'
  have ind : AlgebraicIndependent ℂ (fun _ : Unit => w) :=
    algebraicIndependent_unique_type_iff.mpr tr
  obtain ⟨P,lo,t⟩ := place_center ind (fun _ => 0)
  change ConstantsIn P at lo
  letI : CharZero (ResidueField P) := lo.characteristic
  have st : Reduces P w 0 := by
    rw [←map_zero (putConstant lo)]
    exact lo.shift (t ())
  have rc : Reduces P c (putConstant lo ((m.a:ℂ)*(m.b:ℂ))) := lo.specialize _
  have nC := (map_ne_zero (putConstant lo)).mpr nc
  obtain ⟨ax,ay⟩ := atZero eq rc nC st
  have reg : ∀ z∈intrinsic h, δ z/z∈O := fun z hz => by
    simpa only [one_mul] using tng.2.2.1 z hz
  have pc : ∀ a : ℂ, DiffPair68 (intrinsic h) δ O (algebraMap ℂ _ a) 0 := by
    intro a
    refine ⟨_,(intrinsic h).algebraMap_mem a,co.specialize a,?_⟩
    rw [Derivation.map_algebraMap]
    exact Reduces.zero O
  have pw : DiffPair68 (intrinsic h) δ O w (-c-w^2) := by
    have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    refine ⟨_,l (first_coords h).2.1,rw,?_⟩
    have b := (qs.sub (rw.pow 2)).sub (cp h co)
    rw [add_sub_cancel_right,add_sub_cancel_right] at b
    convert b using 1
    dsimp only [c]
    ring
  intro n j v rv nv mem
  have pv : DiffPair68 (intrinsic h) δ O v (v*((n:ResidueField O)*y-(j:ResidueField O)*x)) := by
    refine ⟨ratio h n j,div_mem (pow_mem (torsion_mem h) n) (pow_mem (intrinsic_jets h 0).1 j),rv,?_⟩
    rw [derivative_ratio nt]
    exact rv.mul (((num O n).mul ry).sub ((num O j).mul rx))
  obtain ⟨i,l,e,f,re,rf,q⟩ := logRational pc pw lo st nw
    (as_member (rc.neg.sub (st.pow 2))) reg nv pv mem
  exact obstruction ax ay nC st rc re rf q

def NotNext (h : Ready u m) (co : ConstantsIn O) (w : ResidueField O) : Prop :=
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  ∀ (n : ℕ) (v : ResidueField O), Reduces O (ratio h n (n+1)) v →
    v≠0 → v ∉ IntermediateField.adjoin ℂ {w}

theorem notNext {co : ConstantsIn O} {w : ResidueField O}
    (b : Bound h co w) : NotNext h co w := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  exact fun n v r nz a => noNext n (b n _ v r nz a)


end FaceZ
end QSR.Integration.Ord.AxisField.Lower
