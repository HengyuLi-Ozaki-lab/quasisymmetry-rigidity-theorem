import LowerGh



noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGh
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastGg FastGg.Taylor
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}
variable {s Z : K} {q : Params} {Xv Tv : ℕ → K} {p : Probe h O}
variable {d U V J : ℂ}

theorem fifth {u v : K} (sn : s≠0) (sm : s∈O) (m : p.M=(s^5)⁻¹)
    (dr : p.drift=v*(s*p.M)) (mv : v∈O) (a : tiny4 O s u) :
    Drift p s u (p.Λ.read (p.M*u)) := by
  have b : Reduces O (s*p.M*u) 0 := by
    unfold tiny4 at a
    convert a using 1
    rw [m];field_simp <;> ring
  have t : Reduces O u 0 := by
    convert smulW1f a (O.pow_mem sm 4) using 1
    rw [div_mul_cancel₀ _ (pow_ne_zero _ sn)]
  refine ⟨⟨t,?_,?_⟩,b,rfl⟩
  · convert smulW1f b (O.toSubring.mul_mem (O.pow_mem sm 3) (as_member a)) using 1
    rw [m];field_simp <;> ring
  · rw [dr,mul_assoc, mul_comm v];exact smulW1f b mv

theorem upperProbe (g : FastGf.Seven h r O w x t) (f : Run h O s w q Z Xv Tv)
    (ms : tiny4 O s (Xv 0-phase5.atK q s))
    (mt : tiny4 O s (Tv 0-phase10.atK q s))
    (mz : tiny4 O s (Z-phase4.atK q s)) :
    ∃ (p : Probe h O) (U V J : ℂ), Weight p s w (35/16) ∧ p.M=(s^5)⁻¹ ∧
      Drift p s (Xv 0-phase5.atK q s) U ∧
      Drift p s (Tv 0-phase10.atK q s) V ∧
      Drift p s (Z-phase4.atK q s) J := by
  obtain ⟨Λ⟩ := projection g.st.base g.st.rx g.nx
  let p : Probe h O := ⟨g.co,g.st.base.tng.2.2.1,Λ,(s^5)⁻¹,inv_mem (pow_mem f.ms 5),(35/16)*w⟩
  have m : p.M=(s^5)⁻¹ := rfl
  have mem := as_member f.sm
  have sn := f.sn
  have u : Near O s (Xv 0) (7/16) := by
    have a := phase5.near q f.co mem
    rw [start5] at a
    obtain ⟨v,nv,hv⟩ := a
    refine ⟨v+s^3*((Xv 0-phase5.atK q s)/s^4),
      O.toSubring.add_mem nv (O.toSubring.mul_mem (O.pow_mem mem 3) (as_member ms)),?_⟩
    rw [hv]
    field_simp
    ring
  obtain ⟨v,nv,hv⟩ := u
  have i : 5*c w*v∈O := O.toSubring.mul_mem (O.toSubring.mul_mem
    (by simpa only [map_ofNat] using f.co 5) (f.co w)) nv
  have d : p.drift=5*c w*v*(s*p.M) := by
    unfold Probe.drift
    have i : c p.ν=35/16*c w := by
      change c (35/16*w)=_
      unfold c;rw [map_mul,map_div₀,map_ofNat,map_ofNat]
    rw [m,Derivation.leibniz_inv,smul_eq_mul,Derivation.leibniz_pow,nsmul_eq_mul,
      smul_eq_mul,f.ds,i,hv,show c (7/16)=7/16 from by unfold c;rw [map_div₀,map_ofNat,map_ofNat]]
    norm_num
    field_simp
    ring
  refine ⟨p,_,_,_,⟨?_,rfl,by norm_num⟩,m,fifth sn mem m d i ms,
    fifth sn mem m d i mt,fifth sn mem m d i mz⟩
  rw [m,mul_inv_cancel₀ (pow_ne_zero _ sn)]
  exact O.one_mem

end QSR.Integration.Ord.AxisField.Lower.FastGh
