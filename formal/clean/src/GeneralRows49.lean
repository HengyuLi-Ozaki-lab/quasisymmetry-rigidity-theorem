import GeneralMac49

/-! The four scaled residues after eliminating the dependent higher jets.
The rows are in the order G, B, DB, D²B. Their common multiplier a/2
is multiplied by four on the last row for integral coefficients. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
variable {F : Type} [Field F]

def FourRows (z w r v t : F) : Prop :=
  16*r^4*w^2 - 68*r^3*w^2*z + 4*r^2*v^2*w^2 + 108*r^2*w^2*z^2 - 4*r*t*v*w - 21*r*v^2*w^2*z + 12*r*w^2*z^3 + t^2 +
    11*t*v*w*z + 27*v^2*w^2*z^2 - 100*w^2*z^4 = 0 ∧
  720*r^4*w^2 - 3040*r^3*w^2*z + 184*r^2*v^2*w^2 + 7968*r^2*w^2*z^2 - 48*r*t*v*w - 504*r*v^2*w^2*z - 9120*r*w^2*z^3 -
    4*t^2 - 72*t*v*w*z + v^4*w^2 - 200*v^2*w^2*z^2 + 2960*w^2*z^4 = 0 ∧
  -2160*r^5*w^2 + 16560*r^4*w^2*z - 584*r^3*v^2*w^2 - 36096*r^3*w^2*z^2 + 544*r^2*t*v*w + 4880*r^2*v^2*w^2*z +
    46656*r^2*w^2*z^3 - 52*r*t^2 - 1928*r*t*v*w*z - 11*r*v^4*w^2 - 11312*r*v^2*w^2*z^2 - 43920*r*w^2*z^4 - 20*t^2*z +
    12*t*v^3*w + 576*t*v*w*z^2 + 73*v^4*w^2*z + 4840*v^2*w^2*z^3 + 18960*w^2*z^5 = 0 ∧
  43200*r^6*w^3 - 391680*r^5*w^3*z + 9040*r^4*v^2*w^3 + 1528896*r^4*w^3*z^2 - 11840*r^3*t*v*w^2 - 107328*r^3*v^2*w^3*z -
    2599680*r^3*w^3*z^3 + 2384*r^2*t^2*w + 65888*r^2*t*v*w^2*z - 444*r^2*v^4*w^3 + 353056*r^2*v^2*w^3*z^2 +
    2055744*r^2*w^3*z^4 - 6624*r*t^2*w*z + 176*r*t*v^3*w^2 - 125952*r*t*v*w^2*z^2 + 784*r*v^4*w^3*z -
    536576*r*v^2*w^3*z^3 - 756480*r*w^3*z^5 + 68*t^2*v^2*w + 4464*t^2*w*z^2 + 1096*t*v^3*w^2*z + 76000*t*v*w^2*z^3 -
    v^6*w^3 + 4292*v^4*w^3*z^2 + 302800*v^2*w^3*z^4 + 120000*w^3*z^6 = 0

variable [CharZero F]

theorem four_wzero {z r v : F} (rows : FourRows z 0 r v 1) : False := by
  have gg := rows.1
  norm_num at gg

theorem four_rone {r v t : F} (rows : FourRows 1 1 r v t) : r = 1 := by
  obtain ⟨gg,bb,cc,dd⟩ := rows
  apply mac_finite r (v^2) (t*v)
  · linear_combination bb + 4*gg
  · linear_combination cc + (52*r+20)*gg
  · linear_combination dd - (2384*r^2 - 6624*r + 68*v^2 + 4464)*gg
  · linear_combination v^2*gg

theorem mac_finite_point (x y : F)
    (aa : x^2 - 480*x - 92*y - 640 = 0)
    (gg : 10*x^2 + 7*x*y - 32*x + y^2 = 0)
    (cc : 62*x^2 + 12*x*y - 1456*x - 304*y - 2304 = 0) : x = 8 ∧ y = -48 := by
  have aux : (964548608:F) * (x - (8)) = 0 := by
    linear_combination (599478*x^2 + 116028*x*y - 17621352*x - 2534760*y + 79955968)*aa + (10674576*x - 233197920)*gg + (-9669*x^2 + 2976564*x - 18860864)*cc
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp aux).resolve_left (by norm_num))
  refine ⟨eq,?_⟩
  rw [eq] at aa
  linear_combination -aa / 92

theorem mac_infinite_point (r x y : F) (nr : r ≠ 0)
    (aa : 784*r^4 + 200*r^2*x - 64*r*y + x^2 = 0)
    (gg : 16*r^4*x + 4*r^2*x^2 - 4*r*x*y + y^2 = 0)
    (cc : -1328*r^5 - 376*r^3*x + 336*r^2*y - 11*r*x^2 + 12*x*y = 0) : x = -4*r^2 ∧ y = 0 := by
  have aux : (1227751424:F) * r^7 * (x - (-4*r^2)) = 0 := by
    linear_combination (840784*r^5 - 2228984*r^3*x + 1440784*r^2*y - 10307*r*x^2 + 11244*x*y)*aa + (92210176*r^3 + 719616*r*x)*gg + (-3201680*r^4 - 96328*r^2*x - 937*x^2)*cc
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp aux).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 7 nr)))
  have zero : r*y = 0 := by
    rw [eq] at aa
    linear_combination -aa / 64
  exact ⟨eq,(mul_eq_zero.mp zero).resolve_left nr⟩


theorem four_finite {r v t : F} (rows : FourRows 1 1 r v t) :
    r = 1 ∧ v^2 = 8 ∧ t = -6*v := by
  have eq := four_rone rows
  subst r
  obtain ⟨gg,bb,cc,_⟩ := rows
  have p := mac_finite_point (v^2) (t*v) (by linear_combination bb + 4*gg)
    (by linear_combination v^2*gg) (by linear_combination cc + 72*gg)
  have nz : v ≠ 0 := by
    rintro rfl
    norm_num at p
  refine ⟨rfl,p.1,mul_right_cancel₀ nz ?_⟩
  linear_combination p.2 + 6*p.1

theorem four_infinite {r v t : F} (chart : r = 1 ∨ v = 1)
    (rows : FourRows 0 1 r v t) : r ≠ 0 ∧ v^2 = -4*r^2 ∧ t = 0 := by
  have nz : r ≠ 0 := by
    rintro rfl
    have ve := chart.resolve_left zero_ne_one
    subst v
    have bad : (1:F) = 0 := by linear_combination rows.2.1 + 4*rows.1
    exact one_ne_zero bad
  obtain ⟨gg,bb,cc,_⟩ := rows
  have p := mac_infinite_point r (v^2) (t*v) nz (by linear_combination bb + 4*gg)
    (by linear_combination v^2*gg) (by linear_combination cc + 52*r*gg)
  have nv : v ≠ 0 := by
    intro vv
    have vv0 : (-4:F)*r^2 = 0 := by rw [← p.1,vv]; ring
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 nz)) vv0
  exact ⟨nz,p.1,(mul_eq_zero.mp p.2).resolve_right nv⟩

end QSR.Integration.Ord.AxisField.Fast
