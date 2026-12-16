import ReadR20af
import ReadH20af
import Bound0af
import Final0ae
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Small0af
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i : K} {ν : ℚ} {ι : ResidueField O}

theorem smallImpossible {F : Type} [Field F] [CharZero F]
    {a b p r z j c : F} (na : a≠0) (nz : z≠0)
    (nz1 : z-1≠0) (nz2 : 2*z-1≠0) (sj : j^2= -1)
    (er : coreR2 a b p r z j c=0)
    (eh : coreH2 a b p r z j c=0) : False := by
  have nj : j≠0 := by intro n;rw [n] at sj;norm_num at sj
  unfold coreR2 at er
  unfold coreH2 at eh
  have tr := (mul_eq_zero.mp er).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) na) nz)
  have th := (mul_eq_zero.mp eh).resolve_left (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero _ na)) nz) nz1)
  have x : 8*c*z-j=0 := by linear_combination -j*tr+8*c*z*sj
  apply mul_ne_zero nj nz2
  linear_combination z*th-(4*z^2+3*z-1)*x

theorem Weak.impossible (r : Remaining) (rows : FieldRows h r) (f : Weak h O e i ν ι) : False := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have sv := f.small r rows
  have van : (2:ℕ)=2 → ShearGd.Z h i∈O := fun _ => f.station sv
  have mt := f.lower r rows 2 (.inr rfl) van (fun _ => sv)
  have hv := Reduces.self (⟨_,mt⟩:O)
  have na : putConstant f.co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nz1 : ((ν-1:ℚ):ResidueField O)≠0 := Rat.cast_ne_zero.mpr (by linarith [f.lt])
  have nz2 : ((2*ν-1:ℚ):ResidueField O)≠0 := Rat.cast_ne_zero.mpr (by linarith [f.lt])
  push_cast at nz1 nz2
  exact smallImpossible na (Rat.cast_ne_zero.mpr f.pos.ne') nz1 nz2 f.sqi
    (readR2 r rows f van hv) (readH2 r rows f van hv)

theorem velocity_of_mass {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (ik : Reduces O (k h) 0) (my : EndW0r.mass h∈O) : δ (k h^2)∈O := by
  by_contra out
  obtain ⟨_,_,p⟩ := clock gen rank co ik my out
  obtain ⟨_,_,f⟩ := start r rows p
  exact f.impossible r rows

theorem finite_zero {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (ik : Reduces O (k h) 0) :
    EndW0r.mass h∈O ∧ δ (k h^2)∈O := by
  have my := Triple0ac.mass_integral gen rank r rows co ik
  exact ⟨my,velocity_of_mass gen rank r rows co ik my⟩

end QSR.Integration.Ord.AxisField.Lower.Small0af
