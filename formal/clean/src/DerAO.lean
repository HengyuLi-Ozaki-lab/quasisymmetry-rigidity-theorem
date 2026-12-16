import NearAO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OrderAO
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}

variable {p z e y T W L : K}

theorem dmu (g : Tangent69 h O η)
    (hp : Near O η p (-2)) (sz : Near O η (η*δ z) (z*(2-z)))
    (hm : Near O η (eqM2g p z e (η*δ z)/η) (mu z T W L))
    (mp : p∈intrinsic h) (mz : z∈intrinsic h) (me : e∈intrinsic h)
    (mt : T∈intrinsic h) (mw : W∈intrinsic h) (ml : L∈intrinsic h)
    (hz : z∈O) (ht : T∈O) (hw : W∈O) (hl : L∈O)
    (de : δ η= -p) (dE : η*δ e=(2-z)*e) (dy : η*δ p=y)
    (dt : η*δ T=(2-p)*T) (dl : η*δ L=2*(p-2)*L) (dw : δ W∈O) :
    Near O η (md p z e y (η*δ z) (η*δ (η*δ z))/η) (dm z T W L) := by
  let M := eqM2g p z e (η*δ z)
  have mk := mul_mem g.inside (intrinsic_stable h _ mz)
  have mm : M∈intrinsic h :=
    sub_mem (add_mem (add_mem (sub_mem (mul_mem (ofNat_mem _ 4) mk) (mul_mem me mp))
      (mul_mem (ofNat_mem _ 4) (pow_mem mz 2))) (mul_mem (mul_mem (ofNat_mem _ 4) mz) mp))
      (mul_mem (ofNat_mem _ 8) mz)
  have mμ : mu z T W L∈intrinsic h := add_mem
    (sub_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 128)) ml) mz)
      (mul_mem mt (add_mem mz (ofNat_mem _ 6))))
    (mul_mem mw (sub_mem (mul_mem (ofNat_mem _ 10) mz) (ofNat_mem _ 20)))
  have a := hm.der g (div_mem mm g.inside) mμ
  have eq : η*δ (mu z T W L) =
      -128*(2*(p-2)*L*z+L*(η*δ z))-
      ((2-p)*T*(z+6)+T*(η*δ z))+
      ((η*δ W)*(10*z-20)+W*(10*(η*δ z))) := by
    unfold mu
    simp only [Derivation.leibniz,map_add,map_sub,map_neg,smul_eq_mul,
      Fast.derivative_numeral δ 128,Fast.derivative_numeral δ 6,
      Fast.derivative_numeral δ 10,Fast.derivative_numeral δ 20]
    linear_combination (-128*z)*dl - (z+6)*dt
  have k := Near.nat O η
  have Z := Near.same η hz
  have wL := Near.same η hl
  have wT := Near.same η ht
  have wW := Near.same η hw
  have dW : Near O η (η*δ W) 0 := Near.zeroOf g (by rwa [mul_div_cancel_left₀ _ g.ne])
  have b := ((((k 128).neg.mul (((((k 2).mul (hp.sub (k 2))).mul wL).mul Z).add (wL.mul sz))).sub
    (((((k 2).sub hp).mul wT).mul (Z.add (k 6))).add (wT.mul sz))).add
    ((dW.mul (((k 10).mul Z).sub (k 20))).add (wW.mul ((k 10).mul sz))))
  have dd : Near O η (η*δ (mu z T W L)) (dm z T W L-2*mu z T W L) := by
    rw [eq]
    convert b using 1 <;> unfold dm mu <;> push_cast <;> ring
  have mov : η*δ M/η=η*δ (M/η)+ -p*(M/η) := by
    have em : M=η*(M/η) := (mul_div_cancel₀ _ g.ne).symm
    rw [mul_div_cancel_left₀ _ g.ne]
    conv_lhs => rw [em,Derivation.leibniz,smul_eq_mul,smul_eq_mul,de]
    ring
  have res := (a.add (hp.neg.mul hm))
  rw [←dy,←Force2aa.derivative η p z e dE]
  rw [mov]
  have cc := O.toSubring.add_mem res.err dd.err
  apply Near.ofErr g
  · have d0 := O.toSubring.add_mem dd.base (O.toSubring.mul_mem (Near.nat O η 2).base hm.base)
    simpa only [Nat.cast_ofNat,sub_add_cancel] using d0
  · unfold M
    convert cc using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower.OrderAO
