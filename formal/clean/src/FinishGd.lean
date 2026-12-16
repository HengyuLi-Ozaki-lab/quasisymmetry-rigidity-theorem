import BoundGd
import UseRGd
import UseHGd
import UseGGd
import StationGa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGd
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc Time0s Time0t TraceGa EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}

def datum (m : Mark Ω B Ψ) (r : Remaining) :=
  4*r.p₂ 0-2*m.b*r.p₂ 2/m.a-m.b*m.lam

theorem endpoint (r : Remaining) (rows : FieldRows h r) (f : Origin h O e i κ ι) :
    let ξ := putConstant f.co (datum m r:ℂ)
    let ℓ := putConstant f.co (m.lam:ℂ)
    let q := putConstant f.co (r.p₂ 1:ℂ)
    ∃ v, Reduces O (Vt h i/e) v ∧ -v=ι*κ^2*(ξ+4)/16-3*q/4-ι*ℓ^2/8 ∧
      (8*ξ+37)*κ^2=21*(ℓ^2-6*ι*q) ∧ datum m r=74/19 ∧ κ^2=57/185*(ℓ^2-6*ι*q) := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  dsimp only
  obtain ⟨v,rv⟩ : ∃ v, Reduces O (Vt h i/e) v :=
    ⟨_,Reduces.self (⟨_,bound r rows f⟩:O)⟩
  have na : putConstant f.co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have a := algebra na f.nz f.sqi (resR_value f r rows rv) (resH_value f r rows rv) (resG_value f r rows rv)
  have id : Xi (putConstant f.co (m.a:ℂ)) (putConstant f.co (m.b:ℂ)) (putConstant f.co (m.lam:ℂ))
      (putConstant f.co (r.p₂ 0:ℂ)) (putConstant f.co (r.p₂ 2:ℂ)) =
      putConstant f.co (datum m r:ℂ) := by
    unfold Xi datum
    push_cast
    simp only [map_sub,map_mul,map_div₀,map_ofNat]
  rw [id] at a
  refine ⟨v,rv,a.1,a.2.1,?_,a.2.2.2⟩
  apply Complex.ofReal_injective
  apply (putConstant f.co).injective
  simpa only [Complex.ofReal_div,Complex.ofReal_ofNat,map_div₀,map_ofNat] using a.2.2.1

theorem sign (r : Remaining) (rows : FieldRows h r) (g : Chart h O (speed h) κ)
    (out : mass h∉O) (q : r.p₂ 1=0) : NonpositiveEnd h O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨i,ι,f⟩ := origin r rows g
  obtain ⟨v,hv,_,_,_,eq⟩ := endpoint r rows f
  have id : κ^2=putConstant g.co ((57/185*m.lam^2:ℝ):ℂ) := by
    rw [q,Complex.ofReal_zero,map_zero,mul_zero,sub_zero] at eq
    simpa only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_ofNat,map_mul,map_div₀,map_pow,map_ofNat] using eq
  obtain ⟨_,small,tr⟩ := ShearGb.unit_trace g out
  refine ⟨small,-(57/185*m.lam^2),neg_nonpos.mpr (by positivity),?_⟩
  have val := tr.sub (g.co.specialize ((-(57/185*m.lam^2):ℝ):ℂ))
  rw [show putConstant g.co ((-(57/185*m.lam^2):ℝ):ℂ)= -κ^2 by
    rw [Complex.ofReal_neg,map_neg,id],sub_self] at val
  exact val

theorem unit_test (r : Remaining) (rows : FieldRows h r) (closed : intrinsic h = L h 3)
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (q : r.p₂ 1=0) : UnitTest h := by
  obtain ⟨g,gen⟩ := generator h closed
  intro O co κ out ik nz
  exact sign r rows (ShearGb.unit_clock gen rank r rows co out ik nz) out q

theorem static (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (closed : intrinsic h = L h 3) (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (tk : Transcendental ℂ (k h)) (ty : Transcendental ℂ (mass h))
    (strong : AllStrong h) : Static h r := by
  obtain ⟨O,co,out⟩ := place_over_field ℂ tk
  have s := strong O co out
  have q : r.p₂ 1=0 :=
    (physical_end r rows ends co out s.2.1 s.2.2).2.1.1.1
  exact stationary r rows ends closed rank tk ty strong (unit_test r rows closed rank q)

end QSR.Integration.Ord.AxisField.Lower.ShearGd
