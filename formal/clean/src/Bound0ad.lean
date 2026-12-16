import ReadLift0ad
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGd Faint0ab
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}

theorem Weak.lower (r : Remaining) (rows : FieldRows h r) (f : Weak h O e i ν ι)
    (M : ℕ) (em : M=0 ∨ M=2) (van : M≠0 → m.lam=0 ∧ r.p₂ 1=0) :
    Vt h i/(e*k h^M)∈O := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  by_contra bad
  have nv : Vt h i≠0 := by
    intro hz; rw [hz,zero_div] at bad;exact bad O.zero_mem
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have sm : Reduces O (e*k h^M/Vt h i) 0 :=
    (Time0s.small_iff (div_ne_zero (mul_ne_zero f.ne (pow_ne_zero M nk)) nv)).mpr (by rwa [inv_div])
  obtain ⟨d,lo,hi,rate⟩ := f.highRate M em nv sm
  have eq := readLift r f nv rate (topLift r rows f M em van nv sm)
  have na : putConstant f.co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nν : (ν:ResidueField O)-1≠0 := by
    rw [show (ν:ResidueField O)-1=((ν-1:ℚ):ResidueField O) by push_cast; try rfl]
    exact Rat.cast_ne_zero.mpr (by linarith [f.lt])
  have nz : ((2*d^3-4*d^2*ν+17*d^2-2*d*ν+14*d+42*ν-69:ℚ):ResidueField O)≠0 :=
    Rat.cast_ne_zero.mpr (indicial lo hi f.pos f.lt).ne
  push_cast at nz
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 na)) nν) nz eq

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
