import FinishY
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0s
open QSR.Target QSR.LocalJet Third IsLocalRing Fast EndW0r
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9500000
set_option maxRecDepth 22000
set_option Elab.async false

open Module
variable {F L : Type} [Field F] [Field L] [Algebra F L] [Algebra ℂ F] [Algebra ℂ L]

theorem commute (d : Derivation ℂ F F) (D : Derivation ℂ L L)
    (h : ∀ c, D (algebraMap F L c) = algebraMap F L (d c))
    [FiniteDimensional F L] (x : L) :
    Algebra.trace F L (D x) = d (Algebra.trace F L x) := by
  classical
  let b := Module.finBasis F L
  have prod (c : F) (y : L) : D (c • y) = c • D y + d c • y := by
    rw [Algebra.smul_def,Derivation.leibniz,h,smul_eq_mul,smul_eq_mul,
      Algebra.smul_def,Algebra.smul_def,mul_comm y]
  have coord (y : L) (i : Fin (finrank F L)) :
      b.coord i (D y) = d (b.coord i y) + ∑ j, (b.coord j y) * (b.coord i (D (b j))) := by
    have dy : D y = ∑ j, D ((b.repr y j) • b j) := by rw [←map_sum,b.sum_repr]
    rw [dy,map_sum]
    simp only [prod,map_add,map_smul,smul_eq_mul,Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    simp [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  have mul (y : L) (i : Fin (finrank F L)) :
      b.coord i (x*y) = ∑ j, (b.coord j y)*(b.coord i (x*b j)) := by
    have e : x*y = ∑ j, b.repr y j • (x*b j) := by
      simp_rw [←mul_smul_comm]
      rw [←Finset.mul_sum,b.sum_repr]
    rw [e,map_sum]
    simp only [map_smul,smul_eq_mul,Basis.coord_apply]
  have diag (i : Fin (finrank F L)) :
      b.coord i (D x * b i) + (∑ j, b.coord j (D (b i))*b.coord i (x*b j)) =
      d (b.coord i (x*b i)) + ∑ j, b.coord j (x*b i)*b.coord i (D (b j)) := by
    rw [←coord,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,
      mul_comm (b i) (D x),mul,add_comm]
  have tot := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => diag i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_comm (f:=fun i j =>
    b.coord j (D (b i))*b.coord i (x*b j))] at tot
  simp_rw [mul_comm (b.coord _ (D (b _))) _] at tot
  rw [Algebra.trace_eq_matrix_trace b,Algebra.trace_eq_matrix_trace b,Matrix.trace,Matrix.trace,map_sum]
  simp only [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul]
  exact add_right_cancel tot

end QSR.Integration.Ord.AxisField.Lower.Time0s

