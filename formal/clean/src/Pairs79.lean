import Assembly77
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


variable {h} {x d y p f q l i : ResidueField O}

theorem divPair79 (a : Pair74 h O η 1 x d) (b : Pair74 h O η 1 y p) (ny : y ≠ 0) :
    Pair74 h O η 1 (x/y) ((d*y-x*p)/y^2) := by
  obtain ⟨r,mr,rr,dr⟩ := a
  obtain ⟨s,ms,rs,ds⟩ := b
  simp only [one_mul] at rr dr rs ds
  refine ⟨_,div_mem mr ms,by rw [one_mul];exact rr.div rs ny,?_⟩
  rw [one_mul,deriv_div δ _ _ (rs.nonzero ny)]
  convert ((dr.mul rs).sub (rr.mul ds)).div (rs.pow 2) (pow_ne_zero 2 ny) using 1
  ring

theorem rootPair79 (co : ConstantsIn O) (ni : i^2 = -1) :
    Pair74 h O η 1 i 0 := by
  let e := putConstant co Complex.I
  have ne : e^2 = -1 := by
    unfold e
    rw [← map_pow,Complex.I_sq,map_neg,map_one]
  have t : i^2 = e^2 := ni.trans ne.symm
  have a : Pair74 h O η 1 e 0 := Pair74.cst co Complex.I
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with rfl|rfl
  · exact a
  · simpa only [neg_zero] using negPair74 a

theorem rates79
    (u : Pair74 h O η 1 x d) (v : Pair74 h O η 1 y p)
    (du : Pair74 h O η 1 d (f+l*d)) (dv : Pair74 h O η 1 p (q+l*p))
    (e : x*f+y*q+d^2+p^2=0) :
    Pair74 h O η 1 (x*d+y*p) (l*(x*d+y*p)) ∧
    Pair74 h O η 1 (y*d-x*p) (y*f-x*q+l*(y*d-x*p)) := by
  constructor
  · convert (u.times du).add (v.times dv) using 1
    linear_combination -e
  · rw [sub_eq_add_neg (y*d)]
    convert (v.times du).add (negPair74 (u.times dv)) using 1
    ring

end QSR.Integration.Ord.AxisField.Lower
