import ReadSv
import FaceSv
import FinishGd
import ExactGm

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SieveSv
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc ShearGd Time0s Time0t EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 90000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e i : K} {κ ι : ResidueField O}

theorem conflict (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι) : False := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  obtain ⟨v,hv,av,_,ξ,sp⟩ := endpoint r rows f
  have hn : putConstant f.co (m.a:ℂ) ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have c := pair_value f r hv (pair_Read r rows f (as_member hv))
  have id : putConstant f.co (ShearGd.datum m r:ℂ) = 74/19 := by
    rw [ξ,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat,map_div₀,map_ofNat,map_ofNat]
  rw [id] at av
  apply cannot hn f.nz f.sqi av _ sp c
  unfold ShearGd.datum at id
  push_cast at id
  simp only [map_sub,map_mul,map_div₀,map_ofNat] at id
  field_simp at id
  linear_combination id / 19

theorem unit_mass (r : Remaining) (rows : FieldRows h r) (closed : intrinsic h = L h 3)
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O)
    (ik : Reduces O (k h) κ) (nz : κ≠0) : mass h ∈ O := by
  by_contra out
  obtain ⟨_,gen⟩ := generator h closed
  obtain ⟨i,ι,f⟩ := origin r rows (ShearGb.unit_clock gen rank r rows co out ik nz)
  exact conflict r rows f

end QSR.Integration.Ord.AxisField.Lower.SieveSv
