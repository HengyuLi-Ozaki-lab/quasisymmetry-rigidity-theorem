import DataAK
import JetsAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}

variable {T W L j : K} {l j₀ i : ResidueField O}

noncomputable section


theorem eps (g : Tangent69 h O η) (nr : r≠0) (sm : Reduces O (η/r) 0)
    (d : Data h O η r z x y T W L j n t w l j₀ i) :
    Wave O r (η*δ W) 0 0 0 := by
  refine Wave.make d.rr nr (Reduces.zero O) ?_
  rw [sub_zero,mul_div_right_comm]
  simpa only [zero_mul] using sm.mul (Reduces.self (⟨_,d.dw⟩ : O))

theorem dmWave (g : Tangent69 h O η) (nr : r≠0) (sm : Reduces O (η/r) 0)
    (d : Data h O η r z x y T W L j n t w l j₀ i) :
    let E := 4*z^2*r+4*z
    Wave O r (md (x-2) z E y (η*δ z) (η*δ (η*δ z))/η)
      (dm z T W L) (dm n t w l) (mdx n t w l) := by
  intro E
  let c := Wave.nat O r
  have wz := Wave.zero r d.rz
  have wt := Wave.zero r d.rt
  have ww := Wave.zero r d.rw
  have wl := Wave.zero r d.rl
  have wδ := eps g nr sm d
  have wT := ((c 2).sub d.hx).mul wt
  have wL := ((c 2).mul (d.hx.sub (c 2))).mul wl
  have wM := Wave.zero r d.wm.base
  have wm₀ : Wave O r (δ (η*mu z T W L)*η/η)
      (dm z T W L) (dm n t w l)
      (1024*l*n^2 - 10*n^2*t + 40*n^2*w - 72*n*t - 120*n*w) := by
    rw [mul_div_cancel_right₀ _ g.ne]
    have eq : δ (η*mu z T W L)=
        -(x-2)*mu z T W L-128*(2*((x-2)-2)*L*z+L*(η*δ z))-
        ((2-(x-2))*T*(z+6)+T*(η*δ z))+
        ((η*δ W)*(10*z-20)+W*(10*(η*δ z))) := by
      unfold mu
      simp only [Derivation.leibniz,map_add,map_sub,map_neg,smul_eq_mul,
        Fast.derivative_numeral δ 128,Fast.derivative_numeral δ 6,
        Fast.derivative_numeral δ 10,Fast.derivative_numeral δ 20,d.de]
      linear_combination (-128*z)*d.dl - (z+6)*d.dt
    rw [eq]
    unfold dm
    convert (((d.hx.neg.mul wM).sub ((c 128).mul ((wL.mul wz).add (wl.mul d.sz)))).sub
      ((wT.mul (wz.add (c 6))).add (wt.mul d.sz))).add
        ((wδ.mul (((c 10).mul wz).sub (c 20))).add (ww.mul ((c 10).mul d.sz))) using 1 <;>
        unfold mu <;> push_cast <;> ring
  have z0 := (show Reduces O (δ η) 2 from by rw [d.de];simpa using d.hx.term.neg)
  have pe : Pair74 h O η (η*r)⁻¹ 1 (n+2) := by
    have ne := mul_ne_zero g.ne nr
    refine ⟨η*r,mul_mem g.inside d.mr,by rw [inv_mul_cancel₀ ne];exact Reduces.one O,?_⟩
    rw [mul_assoc,←div_eq_inv_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    convert d.sr.add z0 using 1
    field_simp
    ring
  have n2 := d.dn.times d.dn
  have dm₁ : Pair74 h O η (η*r)⁻¹ (mx n t w l)
      (464*l*n^3 + 928*l*n^2 - n^3*t - 28*n^3*w + 10*n^2*t + 168*n^2*w - 104*n*t - 144*t) := by
    unfold mx
    convert (((((negPair74 ((d.ldot.num 464).times n2)).add (n2.times d.tdot)).add
      ((n2.num 28).times d.wdot)).add (negPair74 ((d.dn.num 10).times d.tdot))).add
        (negPair74 (d.tdot.num 24))).times pe using 1 <;> push_cast <;> ring
  let m₀ := eqM2g (x-2) z E (η*δ z)
  have me : E∈intrinsic h := add_mem
    (mul_mem (mul_mem (ofNat_mem _ 4) (pow_mem d.mz 2)) d.mr) (mul_mem (ofNat_mem _ 4) d.mz)
  have mp := sub_mem d.mx (ofNat_mem _ 2)
  have mk := mul_mem g.inside (intrinsic_stable h _ d.mz)
  have mm : m₀∈intrinsic h :=
    sub_mem (add_mem (add_mem (sub_mem (mul_mem (ofNat_mem _ 4) mk) (mul_mem me mp))
      (mul_mem (ofNat_mem _ 4) (pow_mem d.mz 2))) (mul_mem (mul_mem (ofNat_mem _ 4) d.mz) mp))
      (mul_mem (ofNat_mem _ 8) d.mz)
  have mμ : mu z T W L∈intrinsic h := add_mem
    (sub_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 128)) d.ml) d.mz)
      (mul_mem d.mt (add_mem d.mz (ofNat_mem _ 6))))
    (mul_mem d.mw (sub_mem (mul_mem (ofNat_mem _ 10) d.mz) (ofNat_mem _ 20)))
  have s : Reduces O ((m₀-η*mu z T W L)/(η*r)) (mx n t w l) := by
    rw [←div_div,sub_div,mul_div_cancel_left₀ _ g.ne] <;> exact d.wm.slope
  have dd := dstep g (sub_mem mm (mul_mem g.inside mμ)) dm₁ s
  have dE : η*δ E=(2-z)*E := by
    unfold E
    rw [map_add,mul_add,d.dd,Derivation.leibniz δ (4:K),smul_eq_mul,smul_eq_mul,
      Fast.derivative_numeral δ 4]
    ring
  have dy : η*δ (x-2)=y := by rw [map_sub,Fast.derivative_numeral δ 2,sub_zero,d.dx]
  rw [←dy,←Force2aa.derivative η (x-2) z E dE]
  refine Wave.make d.rr nr wm₀.base ?_
  rw [map_sub,mul_sub,←div_div,sub_div] at dd
  convert dd.add wm₀.slope using 1
  · unfold m₀
    ring
  · unfold mdx
    ring
end
end QSR.Integration.Ord.AxisField.Lower.MixedAK
