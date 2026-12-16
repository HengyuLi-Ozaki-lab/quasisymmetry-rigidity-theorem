import Collision2j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 210000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

theorem noIII2j (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (bn : b=4*n) (np : p≠ -2) (hn : n=2*(p+2)) (hq : q= -2*(p+1)*(p+2)) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let x := η*δ P-v2j P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-2*(P+2)
  have ns : putConstant co s≠0 := by
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0=>g.ne (by rw [h0,inv_zero]))
  have b8 : b=8*(p+2) := by rw [bn,hn]; ring
  have nb : b≠0 := by
    rw [b8]
    intro u
    apply np
    linear_combination u/8
  have iz : z2g h s∈O := by by_contra t; exact nb (pole.mp t)
  let z := IsLocalRing.residue O (⟨z2g h s,iz⟩ : O)
  have rz : Reduces O (z2g h s) z := Reduces.self (⟨_,iz⟩ : O)
  have eq0 : putConstant co s*t-8*(p+2)*z=0 := by
    have red := data.factor.mul rz
    rw [mul_assoc _ (z2g h s)⁻¹,inv_mul_cancel₀ data.nonzero,mul_one] at red
    have e := ((co.specialize s).mul face.speed).unique red
    rw [e,b8,sub_self]
  have nz : z≠0 := by
    intro ez
    rw [ez,mul_zero,sub_zero] at eq0
    exact mul_ne_zero ns face.nt eq0
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mp : P∈intrinsic h := mul_mem (pow_mem g.inside 2) (intrinsic_stable h _ (lo (first_coords h).2.2.2))
  have ms := (jet2g g st hw hu face dq s data.sign).zmem
  have red1 : Reduces O (1*P) p := by rw [one_mul]; exact face.curvature
  have rq := replace2g g face.dp mp red1
  rw [one_mul] at rq
  have c2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have c8 : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have sx : Reduces O x 0 := by
    have a := rq.sub ((c2.neg.mul (face.curvature.add (Reduces.one O))).mul (face.curvature.add c2))
    rw [hq,sub_self] at a
    exact a
  have sy : Reduces O y 0 := by
    have a := data.rate.sub (c2.mul (face.curvature.add c2))
    rw [hn,sub_self] at a
    exact a
  have sb := data.factor.sub (c8.mul (face.curvature.add c2))
  rw [b8,sub_self] at sb
  have mx : x∈intrinsic h := sub_mem (mul_mem g.inside (intrinsic_stable h _ mp))
    (mul_mem (mul_mem (neg_mem (natCast_mem _ 2)) (add_mem mp (one_mem _))) (add_mem mp (natCast_mem _ 2)))
  have my : y∈intrinsic h := sub_mem (add_mem mp (mul_mem (mul_mem (inv_mem ms) g.inside) (intrinsic_stable h _ ms)))
    (mul_mem (natCast_mem _ 2) (add_mem mp (natCast_mem _ 2)))
  exact collision2j r rows co st g hx hw (as_member hu) face.speed face.nt face.dt rfl mp
    face.curvature np (by rw [←hq]; exact face.dp) data.sq ns ms rz nz rfl rfl mx my sx sy sb eq0

end QSR.Integration.Ord.AxisField.Lower
