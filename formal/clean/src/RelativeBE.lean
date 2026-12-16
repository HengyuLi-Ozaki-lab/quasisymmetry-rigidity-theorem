import PowerBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE

open CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R S T : K} {σ : ℕ → K}

theorem flowTiny (l : DeepMotion h O η σ) (tan : Tangent69 h O η) {z : Form65}
    (ok : goodAS z=true) (hz : Tiny134 O T (z.eval σ)) :
    Tiny134 O T ((D6 z).eval σ) := by
  have d := hz.rate tan one_ne_zero (show Reduces O (η/η) 1 from by rw[div_self tan.ne];exact Reduces.one O)
    (prefixMem l.old.inside ok)
  rw [diff_specAS l.drive _ ok] at d
  exact d

theorem flowB (v : Stage O R σ) (l : DeepMotion h O η σ) (tan : Tangent69 h O η)
    (d : Defects O σ T) (hm : Tiny134 O T (gapM.eval σ)) (hq : Tiny134 O T (gapQ.eval σ))
    (hg : Tiny134 O T (g.eval σ))
 :
    Tiny134 O T (b.eval σ) := by
  letI : CharZero (ResidueField O) := v.co.characteristic
  have rate := flowTiny l tan (by decide +kernel : goodAS g=true) hg
  have e := d.b
  change Tiny134 O T ((subHW1j (subHW1j (subHW1j (subHW1j (subHW1j (.mul (.lit 12) (D6 g)) (.mul dBM gapM)) (.mul dBQ gapQ)) (.mul dBG g)) (.mul dBB b)) (.mul (.lit 12) b)).eval σ) at e
  simp only [subHW1j_eval,mul_evalHW1j] at e
  have t := (((rate.mul (member131 v.mem (.lit 12))).sub (hm.mul (member131 v.mem dBM))).sub
      (hq.mul (member131 v.mem dBQ))).sub (hg.mul (member131 v.mem dBG))

  have zb : dBB.eval σ=0 := by rw [dBB,lit_evalHW1j,Int.cast_zero]
  rw [zb,zero_mul,sub_zero] at e
  have q := t.sub e

  rw [sub_sub_cancel,lit_evalHW1j (n:=12),Int.cast_ofNat] at q
  exact q.cancel (CubicI.num O 12) (by norm_num)

theorem flowC (v : Stage O R σ) (l : DeepMotion h O η σ) (tan : Tangent69 h O η)
    (d : Defects O σ T) (hm : Tiny134 O T (gapM.eval σ)) (hq : Tiny134 O T (gapQ.eval σ))
    (hg : Tiny134 O T (g.eval σ))
    (hb : Tiny134 O T (b.eval σ)) :
    Tiny134 O T (c.eval σ) := by
  letI : CharZero (ResidueField O) := v.co.characteristic
  have rate := flowTiny l tan (by decide +kernel : goodAS b=true) hb
  have e := d.c
  change Tiny134 O T ((subHW1j (subHW1j (subHW1j (subHW1j (subHW1j (.mul (.lit 108) (D6 b)) (.mul dCM gapM)) (.mul dCQ gapQ)) (.mul dCG g)) (.mul dCB b)) (.mul (.lit 12) c)).eval σ) at e
  simp only [subHW1j_eval,mul_evalHW1j] at e
  have t := (((rate.mul (member131 v.mem (.lit 108))).sub (hm.mul (member131 v.mem dCM))).sub
      (hq.mul (member131 v.mem dCQ))).sub (hg.mul (member131 v.mem dCG))

  have q := (t.sub (hb.mul (member131 v.mem dCB))).sub e

  rw [sub_sub_cancel,lit_evalHW1j (n:=12),Int.cast_ofNat] at q
  exact q.cancel (CubicI.num O 12) (by norm_num)

theorem flowF (v : Stage O R σ) (l : DeepMotion h O η σ) (tan : Tangent69 h O η)
    (d : Defects O σ T) (hm : Tiny134 O T (gapM.eval σ)) (hq : Tiny134 O T (gapQ.eval σ))
    (hg : Tiny134 O T (g.eval σ))
    (hb : Tiny134 O T (b.eval σ)) (hc : Tiny134 O T (c.eval σ)) :
    Tiny134 O T (f.eval σ) := by
  letI : CharZero (ResidueField O) := v.co.characteristic
  have rate := flowTiny l tan (by decide +kernel : goodAS c=true) hc
  have e := d.f
  change Tiny134 O T ((subHW1j (subHW1j (subHW1j (subHW1j (subHW1j (subHW1j (.mul (.lit 4) (D6 c)) (.mul dFM gapM)) (.mul dFQ gapQ)) (.mul dFG g)) (.mul dFB b)) (.mul (.lit 48) c)) (.mul (.lit 4) f)).eval σ) at e
  simp only [subHW1j_eval,mul_evalHW1j] at e
  have t := (((rate.mul (member131 v.mem (.lit 4))).sub (hm.mul (member131 v.mem dFM))).sub
      (hq.mul (member131 v.mem dFQ))).sub (hg.mul (member131 v.mem dFG))

  have q := ((t.sub (hb.mul (member131 v.mem dFB))).sub
    (hc.mul (member131 v.mem (.lit 48)))).sub e

  rw [sub_sub_cancel,lit_evalHW1j (n:=4),Int.cast_ofNat] at q
  exact q.cancel (CubicI.num O 4) (by norm_num)

theorem relative (v : Stage O R σ) (l : DeepMotion h O η σ) (tan : Tangent69 h O η)
    (i : Inputs O σ T) (d : Defects O σ T) : Output O σ T := by
  have hm := pullM v i d
  have hd := pullD l tan hm
  have hq := pullQ v i d hd hm
  have hg := pullRow v i d hd hm hq
  have hb := flowB v l tan d hm hq hg
  have hc := flowC v l tan d hm hq hg hb
  exact ⟨hm,hq,hg,hb,hc,flowF v l tan d hm hq hg hb hc⟩

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
