import FactorN1p
import JetsN1p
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
variable {e : K} {R Y z d : ResidueField O}

theorem observeN1p (r : Remaining) (rows : FieldRows h r) (g : MovingW0j h O e R)
    (md : Reduces O ((k h)⁻¹*X h) d) (mz : Reduces O ((k h)⁻¹*V76 h) z)
    (nz : (k h)⁻¹*V76 h≠0) (dv : Reduces O (e*δ (V76 h)/V76 h) Y)
    (se : Reduces O (e/((k h)⁻¹*V76 h)) 0) :
    faceN1p (putConstant g.co (m.a:ℂ)) d R Y=0 := by
  have co := g.co
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nv := right_ne_zero_of_mul nz
  let t := (k h)⁻¹
  have hk : Reduces O (t*k h) 1 := by rw [inv_mul_cancel₀ nk];exact Reduces.one O
  have hx : Reduces O (e*X h) 1 := by rw [g.one];exact Reduces.one O
  have hw := smulW1f g.te g.iw
  obtain ⟨dx,fx⟩ := xjetsW1i h g.still g.me g.ne g.one g.de
  have gx := xthirdW0j g
  obtain ⟨p,q,s⟩ := yjetsN1p g vmemW1i nv dv
  have factor {b : K} (m : b/(t*V76 h)∈O) : b∈O := by
    have v := O.toSubring.mul_mem m (as_member mz)
    rwa [div_mul_cancel₀ _ nz] at v
  have mp := factor (as_member p)
  have mq := factor (as_member q)
  have cq : q68 h∈O := O.toSubring.mul_mem (co _) (co _)
  have re (v : ℝ) : realInclusion v∈O := co (v:ℂ)
  have m₁ := smulW1f se (memtailH1W0k (re m.a) cq (re m.lam) (re r.K₀)
    (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (re (r.m₂ 0)) (re (r.m₂ 1)) (re (r.m₂ 2))
    (re (r.f₃ 0)) (re (r.f₃ 1)) (re (r.f₃ 2)) (re (r.f₃ 3)) (re r.n₂)
    (as_member g.st) (as_member g.te) (as_member md) (as_member hk)
    (as_member hw) (as_member hx) (as_member dx) (as_member fx) (as_member gx) (as_member mz) mp mq)
  have face := readN1p (co.specialize (m.a:ℂ)) ((co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ)))
    (co.specialize (m.lam:ℂ)) (co.specialize (r.p₂ 0:ℂ)) (co.specialize (r.p₂ 2:ℂ))
    md hk hw hx dx fx gx (Reduces.one O) p q s
  have va : Reduces O (t^2*e^2*V76 h) 0 := by
    have l := (g.st.mul (g.te.pow 2)).mul mz
    rw [zero_mul,zero_mul] at l
    convert l using 1
    unfold t
    ring
  have c30 : Reduces O 30 30 := by simpa only [map_ofNat] using co.specialize (30:ℂ)
  have c78 : Reduces O 78 78 := by simpa only [map_ofNat] using co.specialize (78:ℂ)
  have lo := (c30.neg.mul (hw.pow 2)).mul (mz.pow 2)
  have hi := (((c78.mul hw).mul (Reduces.self (⟨_,mp⟩:O))).mul mz)
  have m₄ := va.mul (c30.mul (mz.pow 2))
  have out := (((lo.add hi).add m₁).add face).add m₄
  simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul,zero_add,add_zero] at out
  have van := normHW0k (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h)
    (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2))
    (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2))
    (realInclusion (r.f₃ 3)) (realInclusion r.n₂)
    (k h) t (X h) (δ (X h)) (δ (δ (X h))) (δ (δ (δ (X h))))
    (V76 h) (δ (V76 h)) (δ (δ (V76 h))) (δ (δ (δ (V76 h)))) e t (t*X h)
    (by rw [mul_left_comm,g.one,mul_one])
  dsimp only [t] at van
  rw [exactHW1j_zero h r rows,mul_zero] at van
  have final := applyN1p nz van
  apply out.unique
  convert Reduces.zero O using 1

end QSR.Integration.Ord.AxisField.Lower
