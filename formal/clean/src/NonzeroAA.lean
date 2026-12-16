import PolyAA
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LiftAA
open FaceZ



theorem nonzero (tw : Transcendental ℂ (W h)) :
    P (W h) (q68 h) ≠ 0 ∧ Q (W h) (q68 h) ≠ 0 ∧ realInclusion m.a ≠ 0 := by
  have nw : W h ≠ 0 := by intro eq;rw [eq] at tw;exact tw isAlgebraic_zero
  have nc : (m.a:ℂ)*(m.b:ℂ) ≠ 0 := by
    rw [←Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr m.laws.elliptic.ne'
  have ind : AlgebraicIndependent ℂ (fun _ : Unit => W h) :=
    algebraicIndependent_unique_type_iff.mpr tw
  obtain ⟨A,b,t⟩ := place_center ind (fun _ => 0)
  change ConstantsIn A at b
  letI : CharZero (ResidueField A) := b.characteristic
  have rw : Reduces A (W h) 0 := by
    rw [←map_zero (putConstant b)]
    exact b.shift (t ())
  let c := putConstant b ((m.a:ℂ)*(m.b:ℂ))
  have rc : Reduces A (q68 h) c := by
    unfold q68
    rw [←map_mul]
    exact b.specialize _
  have ne : c ≠ 0 := (map_ne_zero (putConstant b)).mpr nc
  have H := ((num A 7).mul (rw.pow 2)).add ((num A 4).mul rc)
  have B := ((num A 11584).mul (rc.pow 4)).sub (((num A 32).mul (rc.pow 3)).mul (rw.pow 2))
  have D := (B.add (((num A 94556).mul (rc.pow 2)).mul (rw.pow 4))).add
    (((num A 132398).mul rc).mul (rw.pow 6))
  have T := (num A 384).mul (D.add ((num A 56889).mul (rw.pow 8)))
  simp only [Nat.cast_ofNat,zero_pow (by decide : 2≠0),zero_pow (by decide : 4≠0),
    zero_pow (by decide : 6≠0),zero_pow (by decide : 8≠0),mul_zero,zero_add,add_zero,sub_zero] at H T
  refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) nw) (H.nonzero (mul_ne_zero (by norm_num) ne)),
    T.nonzero (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero _ ne))),?_⟩
  exact (map_ne_zero (algebraMap ℂ K)).mpr (left_ne_zero_of_mul nc)

theorem lead_of_poly {p x n : K} (mp : p ∈ FW1g h) (mn : n ∈ FW1g h) (np : p≠0)
    (dx : Small h (p*x-n)) : Lead h x := by
  refine ⟨n/p,div_mem mn mp,?_⟩
  convert dx.mul (lo h _ (inv_mem mp)) using 1
  field_simp
  <;> ring

theorem prepare (r : Remaining) (rows : FieldRows h r) (nt : torque h≠0)
    (tw : Transcendental ℂ (W h)) :
    Splits h (ringA h) ∧ Forces h (ringA h) := by
  have mw := memW h
  have mc := memQ h
  have mp : P (W h) (q68 h) ∈ FW1g h := by unfold P;exact (mul_mem (mul_mem (ofNat_mem _ 52) mw)
    (add_mem (mul_mem (ofNat_mem _ 7) (pow_mem mw 2)) (mul_mem (ofNat_mem _ 4) mc)))
  have mn : N (W h) (q68 h) ∈ FW1g h := by unfold N;exact (mul_mem (ofNat_mem _ 2)
    (add_mem (add_mem (mul_mem (ofNat_mem _ 252) (pow_mem mw 4))
      (mul_mem (mul_mem (ofNat_mem _ 171) mc) (pow_mem mw 2))) (mul_mem (ofNat_mem _ 60) (pow_mem mc 2))))
  have ms : S (W h) (q68 h) ∈ FW1g h := by unfold S;exact (mul_mem (mul_mem (ofNat_mem _ 2)
    (add_mem (mul_mem (ofNat_mem _ 7) (pow_mem mw 2)) (mul_mem (ofNat_mem _ 4) mc)))
    (add_mem (mul_mem (ofNat_mem _ 10) (pow_mem mw 2)) (mul_mem (ofNat_mem _ 2) mc)))
  have mq : Q (W h) (q68 h) ∈ FW1g h := by unfold Q;exact (mul_mem (ofNat_mem _ 384)
      (add_mem (add_mem (add_mem
        (sub_mem (mul_mem (ofNat_mem _ 11584) (pow_mem mc 4)) (mul_mem (mul_mem (ofNat_mem _ 32) (pow_mem mc 3)) (pow_mem mw 2)))
        (mul_mem (mul_mem (ofNat_mem _ 94556) (pow_mem mc 2)) (pow_mem mw 4)))
        (mul_mem (mul_mem (ofNat_mem _ 132398) mc) (pow_mem mw 6)))
        (mul_mem (ofNat_mem _ 56889) (pow_mem mw 8))))
  have ma : realInclusion m.a ∈ FW1g h := (FW1g h).algebraMap_mem _
  obtain ⟨np,nq,na⟩ := nonzero tw
  obtain ⟨dx,dy,t⟩ := mxpoly r rows nt
  refine ⟨split_of_heads nt (lead_of_poly mp mn np dx) (lead_of_poly mp ms np dy),
    _,mul_mem ma mq,mul_ne_zero na nq,?_⟩
  have err := finalQ (lo h _ mw) (lo h _ mc) (memX h) (memY h) dx dy (dotX nt dx)
  convert (t.mul (lo h _ (pow_mem mp 2))).sub ((mulU err).mul (lo h _ ma)) using 1
  ring

end LiftAA
end QSR.Integration.Ord.AxisField.Lower
