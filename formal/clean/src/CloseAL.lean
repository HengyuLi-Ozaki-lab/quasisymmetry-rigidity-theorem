import ReduceAL
import ReadAL
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TestAL
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [_root_.Field F]

theorem close (r : Remaining)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0)
    (four : FourthAI h r O s) (rat : ScaleI.Ratios h O s n)
    (get : Ratio h s ≠ 0 → Reduces O ((X h)⁻¹/Ratio h s) 0 → Derived h O co s r n t w) :
    Ratio h s/(X h)⁻¹ ∈ O := by
  letI : CharZero (ResidueField O) := co.characteristic
  let η := (X h)⁻¹
  let T := η*k h^2
  let S := algebraMap ℂ K s
  let z := centre h s
  let d := First2x.shift h s
  let R := Ratio h s
  by_contra out
  obtain ⟨j,one,_,red⟩ := pole_inverse out
  have sm : Reduces O (η/R) 0 := ⟨j,by rw [eq_inv_of_mul_eq_one_left one,inv_div],red⟩
  have nr : R ≠ 0 := by
    intro hh
    apply out
    change R/η∈O
    rw [hh,zero_div]
    exact O.zero_mem
  have nz := data.rate.nonzero hn
  have m4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have ff := m4.mul (data.rate.pow 2)
  change Reduces O (4*z^2) (4*n^2) at ff
  have nf : 4*n^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  have dr : 4*z^2*R=d := mul_div_cancel₀ _ (ff.nonzero nf)
  have fz : z ≠ 0 := nz
  have nd : d≠0 := by rw [←dr];exact mul_ne_zero (ff.nonzero nf) nr
  have sd : Reduces O (η/d) 0 := by
    have val := sm.div ff nf
    change Reduces O (η/R/(4*z^2)) _ at val
    rw [show η/R/(4*z^2) = η/d by rw [←dr];simp only [div_eq_mul_inv,mul_inv_rev];ring,zero_div] at val
    exact val
  obtain ⟨xx,yy⟩ := rat nd sd
  have along (a : K) : a/d*(4*z^2)=a/R := by rw [←dr];field_simp <;> ring
  have rx := xx.mul ff
  have ry := yy.mul ff
  change Reduces O ((P h+2)/d*(4*z^2)) _ at rx
  change Reduces O (η*δ (P h)/d*(4*z^2)) _ at ry
  rw [along,show -3/(2*n)*(4*n^2)= -6*n by field_simp;ring] at rx
  rw [along,show -3/n*(4*n^2)= -12*n by field_simp;ring] at ry
  obtain ⟨_,_,small,_⟩ := First2x.coordinates r st g hw hu face dq data pole hp hq hn
  have rr : Reduces O R 0 := by simpa only [zero_div] using small.div ff nf
  have sx := rx.mul rr
  have sy := ry.mul rr
  rw [div_mul_cancel₀ _ nr,mul_zero] at sx sy
  have iz : z2g h s ∈ O := by
    obtain ⟨bn,_,_⟩ := First2x.in_family g data hp hq
    exact Classical.byContradiction (fun bad => mul_ne_zero (by norm_num) hn (bn.symm.trans (pole.mp bad)))
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have val := assemble r g (actualAI r g hw face data iz mz) nz four
  have ns : putConstant co s ≠ 0 := by
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have rl := (co.specialize s).div (face.speed.pow 2) (pow_ne_zero _ face.nt)
  have rj := co.specialize ((m.a:ℂ)*((r.K₀:ℂ)-4*(m.lam:ℂ))/s)
  have ri := co.specialize ((m.a:ℂ)*(m.lam:ℂ)/s)
  simp only [map_div₀,map_mul,map_sub,map_ofNat] at rj ri
  exact no_profile co sx sy data.rate rr face.speed hw rl rj ri hn face.nt nr g.ne sm rx ry val (get nr sm)

end QSR.Integration.Ord.AxisField.Lower.TestAL
