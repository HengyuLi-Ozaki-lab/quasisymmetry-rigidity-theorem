import EndSta
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa
namespace Flat

def MildAt (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → k h∈O →
    Z₀ h∈O ∧ δ (sqU h)∈O ∧ ((k h)⁻¹∈O → torque h∈O)
theorem first {r : Remaining} (rows : FieldRows h r) (ends : EndsW0j h)
    (pole : AllStrong h) (f : MildAt h) :
    ∃ d : ℝ, sqU h=point h^2+realInclusion d := by
  have regular : ∀ O : ValuationSubring K, ConstantsIn O → sqU h-point h^2∈O := by
    intro O co
    by_cases ik : k h∈O
    · exact dif (in_U co ik) (pwr (in_x co ik (f O co ik).1))
    obtain ⟨w,b⟩ := atPole rows ends co (pole O co ik)
    exact b.readSquare
  have real : conjugateK (sqU h-point h^2)=sqU h-point h^2 := by
    rw [map_sub,map_pow,point_real,realU]
  obtain ⟨d,eq⟩ := real_of_regular real regular
  exact ⟨d,by linear_combination eq⟩


variable {d : ℝ}
theorem smallPoint (co : ConstantsIn O) (eq : sqU h=point h^2+realInclusion d)
    (nd : d≠0) (sm : Reduces O (point h) 0) : (k h)⁻¹∈O := by
  have r := (sm.pow 2).add (co.specialize (d:ℂ))
  rw [zero_pow (by decide : 2≠0),zero_add] at r
  change Reduces O (point h^2+realInclusion d) _ at r
  rw [←eq] at r
  have nu : (sqU h)⁻¹∈O := by
    by_contra ku
    have ne : sqU h≠0 := fun q => ku (by rw [q,inv_zero];exact O.zero_mem)
    have z := r.unique ((small_iff ne).mpr ku)
    exact nd (Complex.ofReal_eq_zero.mp ((map_eq_zero_iff _ (putConstant co).injective).mp z))
  apply square
  have i := prod (prod (numeral co 2) (ci h co)) nu
  convert i using 1
  rw [sqU,U₀,inv_pow,inv_div]
  have nc := nz h
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  field_simp <;> ring

theorem finite (co : ConstantsIn O) (eq : sqU h=point h^2+realInclusion d)
    (nd : d≠0) (f : MildAt h) (ik : k h∈O) : δ (point h)∈O := by
  obtain ⟨iz,idu,ti⟩ := f O co ik
  have cd : δ (realInclusion d)=0 := Derivation.map_algebraMap δ (d:ℂ)
  have dx : δ (sqU h)=2*point h*δ (point h) := by rw [eq,map_add,dsq,cd,add_zero]
  have ix := in_x co ik iz
  by_cases nx : point h=0
  · rw [nx,map_zero];exact O.zero_mem
  by_cases ip : (point h)⁻¹∈O
  · have j := prod (prod (reciprocal co 2) ip) idu
    rw [dx] at j
    convert j using 1
    field_simp <;> ring
  have sm := (small_iff nx).mpr ip
  have it := ti (smallPoint co eq nd sm)
  have ia : normA h∈O := by rw [norm_eq];exact regular co _
  have i2 := numeral co 2
  have i4 := numeral co 4
  have ir := regular co d
  have j : point h^3+2*point h^2+(2*realInclusion d-2*normA h)∈O := by
    repeat' first | assumption | apply dif | apply sum | apply pwr | apply prod | apply minus
  have z := (smulW1f sm j).sub ((co.specialize (d:ℂ)).pow 2)
  change Reduces O (point h*_-realInclusion d^2) _ at z
  rw [show point h*(point h^3+2*point h^2+(2*realInclusion d-2*normA h))-realInclusion d^2 =
    denom (point h) (realInclusion d) (normA h) by unfold denom;ring] at z
  have iv : (denom (point h) (realInclusion d) (normA h))⁻¹∈O := by
    apply Classical.byContradiction;intro kn
    have ne : denom (point h) (realInclusion d) (normA h)≠0 :=
      fun q => kn (by rw [q,inv_zero];exact O.zero_mem)
    have y := z.unique ((small_iff ne).mpr kn)
    rw [zero_sub,neg_eq_zero,pow_eq_zero_iff (by decide : 2≠0)] at y
    exact nd (Complex.ofReal_eq_zero.mp ((map_eq_zero_iff _ (putConstant co).injective).mp y))
  have ne : denom (point h) (realInclusion d) (normA h)≠0 := by
    intro q
    rw [q] at z
    have y := z.unique (Reduces.zero O)
    rw [zero_sub,neg_eq_zero,pow_eq_zero_iff (by decide : 2≠0)] at y
    exact nd (Complex.ofReal_eq_zero.mp ((map_eq_zero_iff _ (putConstant co).injective).mp y))
  have im : drive h∈O := by
    rw [drive,div_eq_mul_inv,←inv_pow]
    exact prod (prod (prod i2 (regular co _)) (dif (regular co _) (prod i2 it))) (pwr (ci h co))
  have u := in_U co ik
  have y := val_mem co ik iz
  have e := prod (prod (reciprocal co 2) iv)
    (prod (prod y u) (dif (sum (sum u (prod i4 ix)) i4) (prod i2 im)))
  rw [←ode h eq cd] at e
  convert e using 1
  field_simp <;> ring

end Flat
end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
