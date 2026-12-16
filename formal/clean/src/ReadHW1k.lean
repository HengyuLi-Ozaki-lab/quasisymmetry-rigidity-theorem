import CheckHW1k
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

variable {x y z D : ResidueField O} {γ v : K}
variable {o f j T Q R : ResidueField O}
noncomputable def fastW1k {F : Type} [Field F] (x D f j z T Q R : F) :=
  Q*D+2*Q*x^2+(R*x+2*T*D*x)-(T*f+2*z*D^2+(2*z*f*x+z*j))

theorem hW1k (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (se : Reduces O η 0)
    (lg : LogW1e h O η) (hw : Reduces O (W h) o)
    {l : K} (nl : l≠0) {b e : ResidueField O}
    (lt : Reduces O ((k h)⁻¹^4/l) b) (le : Reduces O (η/l) e)
    (vz : Reduces O ((k h)⁻¹^2*η*V76 h) (-2))
    (vt : Reduces O ((k h)⁻¹^2*η*η*δ (V76 h)) T)
    (vq : Reduces O ((k h)⁻¹^2*η*η^2*δ (δ (V76 h))) Q)
    (vr : Reduces O ((k h)⁻¹^2*η*η^3*δ (δ (δ (V76 h)))) R)
    (hx : Reduces O (η*X h) x) (hd : Reduces O (η^2*δ (X h)) D)
    (hf : Reduces O (η^3*δ (δ (X h))) f) (hj : Reduces O (η^4*δ (δ (δ (X h)))) j) :
    e*6*(-2)^2*(13*T*o+5*(-2)^2) -
    b*48*(putConstant co (m.a:ℂ))^2*fastW1k x D f j (-2) T Q R = 0 := by
  have u := lowW1k h r co st se nl (as_member lt) (as_member le)
    (slotsW1k h r co lg (as_member hw)) 6 5 1 remHW1k certHW1k
  change Reduces O (_ * (6*read55 h r HP74-read55 h r mainHW1k)) 0 at u
  rw [vanish74 h r rows,mul_zero,zero_sub,mul_neg,pow_one] at u
  have lv := u.neg
  rw [neg_neg,neg_zero] at lv
  have rv : read55 h r symV76 = V76 h := by
    change (k h)^2 * read55 h r s73 = V76 h
    rw [(readS74 h r).1];rfl
  have rx := (readS74 h r).2.1
  have rw' := (readS74 h r).2.2.1
  have a : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have m2 : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have m5 : Reduces O (5:K) 5 := by simpa only [map_ofNat] using co.specialize (5:ℂ)
  have m6 : Reduces O (6:K) 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have m13 : Reduces O (13:K) 13 := by simpa only [map_ofNat] using co.specialize (13:ℂ)
  have m48 : Reduces O (48:K) 48 := by simpa only [map_ofNat] using co.specialize (48:ℂ)
  have left := (((le.mul m6).mul (vz.pow 2)).mul (((m13.mul vt).mul hw).add (m5.mul (vz.pow 2))))
  have right := (((vq.mul hd).add ((m2.mul vq).mul (hx.pow 2))).add
      ((vr.mul hx).add (((m2.mul vt).mul hd).mul hx))).sub
      (((vt.mul hf).add ((m2.mul vz).mul (hd.pow 2))).add
       ((((m2.mul vz).mul hf).mul hx).add (vz.mul hj)))
  have pr := left.sub (((lt.mul m48).mul (a.pow 2)).mul right)
  have id : read55 h r mainHW1k =
      6*(V76 h)^2*(13*δ (V76 h)*W h+5*(V76 h)^2*(k h)⁻¹^2) -
      48*(realInclusion m.a)^2*fastW1k (X h) (δ (X h)) (δ (δ (X h))) (δ (δ (δ (X h))))
        (V76 h) (δ (V76 h)) (δ (δ (V76 h))) (δ (δ (δ (V76 h)))) := by
    rw [←rv,←rx,←rw'];rfl
  rw [id] at lv
  exact pr.unique (by convert lv using 1;unfold fastW1k;ring)

end QSR.Integration.Ord.AxisField.Lower
