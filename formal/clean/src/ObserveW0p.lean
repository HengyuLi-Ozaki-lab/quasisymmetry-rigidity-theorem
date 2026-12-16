import GainW0o
import JetsW0o
import NormW0o
import MemW0o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {e : K}

theorem forceW0p {y z a u : K} {d : ResidueField O}
    (ne : e≠0) (na : a≠0) (ra : Reduces O a d) (nd : d≠0)
    (iu : u/e∈O) (eq : 0=e*(a*(y-z)+u)) : (z-y)/e∈O := by
  have van := (mul_eq_zero.mp eq.symm).resolve_left ne
  have i := O.toSubring.mul_mem iu (as_member ((Reduces.one O).div ra nd))
  rw [show z-y=u/a by field_simp;linear_combination -van]
  convert i using 1
  ring

theorem observeW0p (r : Remaining) (rows : FieldRows h r)
    (g : MovingW0j h O e 1) (ok : X h/k h∈O) (ip : δ (V76 h)∈O) {β ρ ν : ResidueField O}
    (rb : Reduces O (bendN1q h e/e) β) (rx : Reduces O (corrN1q h e/e) ρ)
    (rv : Reduces O (V76 h) ν) :
    let b := bendN1q h e/e
    let y := (e^3*δ (δ (X h))-2)/e
    let z := (e^4*δ (δ (δ (X h)))-6)/e
    (e^2*δ (δ (δ (V76 h)))+2*(e*δ (δ (V76 h)))+2*δ (V76 h)-
      (3*b+2*y+z)*V76 h)/e∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  let a := realInclusion m.a
  let b := bendN1q h e/e
  let x := corrN1q h e/e
  let y := (e^3*δ (δ (X h))-2)/e
  let z := (e^4*δ (δ (δ (X h)))-6)/e
  let H := (k h)⁻¹/e
  have ne := g.ne
  have ih : H∈O := by
    dsimp only [H]
    rwa [eq_inv_of_mul_eq_one_left g.one,div_inv_eq_mul,←div_eq_inv_mul]
  have et : (k h)⁻¹=e*H := (mul_div_cancel₀ _ ne).symm
  have ej : e^2*k h^2=e*b-4 := by unfold b bendN1q;rw [mul_div_cancel₀ _ ne]; ring
  have el : e^2*δ (X h)=1+e*x := by unfold x corrN1q;rw [mul_div_cancel₀ _ ne]; ring
  have em : e^3*δ (δ (X h))=2+e*y := by unfold y;rw [mul_div_cancel₀ _ ne]; ring
  have en : e^4*δ (δ (δ (X h)))=6+e*z := by unfold z;rw [mul_div_cancel₀ _ ne]; ring
  obtain ⟨ry,rz⟩ := xjetsW0o g rx
  obtain ⟨rp,rq,rr⟩ := vanishJetsW0o g vmemW1i (as_member rv)
  have re (s : ℝ) : realInclusion s ∈ O := g.co (s:ℂ)
  have cq : q68 h∈O := O.toSubring.mul_mem (re m.a) (re m.b)
  have ex : e*X h∈O := by rw [g.one];exact O.one_mem
  have j : e^2*k h^2∈O := by
    rw [ej]
    exact O.toSubring.sub_mem (O.toSubring.mul_mem (as_member g.te) (as_member rb))
      (natCast_mem O.toSubring 4)
  have md := (xjetsW1i h g.still g.me g.ne g.one g.de).1
  have high := memTailW0o (re m.a) cq (re m.lam) g.iw (re r.K₀)
    (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (re (r.m₂ 0)) (re (r.m₂ 1))
    (re (r.m₂ 2)) (re (r.f₃ 0)) (re (r.f₃ 1)) (re (r.f₃ 2)) (re (r.f₃ 3))
    (re r.n₂) (as_member g.st) (as_member rv) (as_member g.te) j ex (as_member md)
    (as_member rp) (as_member rq)
  have low := memLowW0o (re m.a) (re m.lam) g.iw (re (r.p₂ 1)) (as_member rv)
    (as_member g.te) ih (as_member rb) (as_member rx) (as_member ry) (as_member rz)
  obtain ⟨dq,dr,_⟩ := vanishJetsW0o g (intrinsic_stable h _ vmemW1i) ip
  have c1 := O.toSubring.add_mem high low
  have c2 := O.toSubring.mul_mem ip (memPW0o (re m.a) g.iw (as_member g.te)
    (as_member rb) (as_member rx) (as_member ry))
  have c3 := O.toSubring.mul_mem (as_member dq) (memQW0o (re m.a) g.iw (as_member rb) (as_member rx))
  have c4 := O.toSubring.mul_mem (as_member dr) (memNW0o (re m.a) g.iw)
  have err := O.toSubring.add_mem (O.toSubring.add_mem (O.toSubring.add_mem c1 c2) c3) c4
  have van := normHW0o a (q68 h) (realInclusion m.lam) (W h)
    (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2))
    (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2))
    (realInclusion (r.f₃ 3)) (realInclusion r.n₂)
    (k h) (k h)⁻¹ (X h) (δ (X h)) (δ (δ (X h))) (δ (δ (δ (X h))))
    (V76 h) (δ (V76 h)) (δ (δ (V76 h))) (δ (δ (δ (V76 h))))
    e H b x y z g.one et ej el em en
  dsimp only [a] at van
  rw [exactHW1j_zero h r rows,mul_zero] at van
  have c48 : Reduces O 48 48 := by simpa only [map_ofNat] using g.co.specialize (48:ℂ)
  have ra := c48.mul ((g.co.specialize (m.a:ℂ)).pow 2)
  have na := (map_ne_zero (algebraMap ℂ K)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nu := (map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  refine forceW0p ne (mul_ne_zero (by norm_num) (pow_ne_zero 2 na)) ra
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 nu)) ?_ van
  convert err using 1
  field_simp <;> ring

end QSR.Integration.Ord.AxisField.Lower
