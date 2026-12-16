import Limit66
import Test66P
import Test66H
import Test66G
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))


include p in
theorem exclude_unit66 (rows : FieldRows h r) (e : residue O c.e = 0) (u1 : c.U = 1)
    (P : Band O ((δ (k h))⁻¹) c.e 3 3 0 (read55 h r principalP66))
    (H : Band O ((δ (k h))⁻¹) c.e 2 4 1 (read55 h r principalH66))
    (G : Band O ((δ (k h))⁻¹) c.e 2 5 2 (read55 h r principalG66))
    (L : Band O ((δ (k h))⁻¹) c.e 1 8 3 (read55 h r Block66.Bpart))
    (t0 : row66B0.check = true) (t1 : row66B1.check = true) : False := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  obtain ⟨s,y,dir⟩ := direction_point66 h r p c rows e u1
  obtain ⟨ρ,atp,r0,r1,r2,_,_,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28⟩ :=
    scale_point66 h r p c u1 s y dir
  have P := P.raise (as_member p.small) le_rfl (by decide : 0 ≤ 1)
  have H := H.raise (as_member p.small) le_rfl (by decide : 1 ≤ 2)
  have G := G.raise (as_member p.small) le_rfl (by decide : 2 ≤ 3)
  have c1 : ((1:ℕ):K) ∈ O := by rw [Nat.cast_one]; exact O.one_mem
  have test := row_limit66 h r p c u1 dir atp r0 r2
  have nz : ρ 2 ≠ 0 := by
    rw [r2]
    exact (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have q2 : ρ 24 ^ 2 = -4 := by
    rw [r24]
    exact (measured_point66 h r p c rows e u1).1
  have ke := as_member p.curv
  have am : realInclusion m.a ∈ O := as_member (p.base.specialize (m.a:ℂ))
  have three : (3:K) ∈ O := by
    simpa only [map_ofNat] using as_member (p.base.specialize (3:ℂ))
  have cp := O.toSubring.mul_mem (O.pow_mem ke 3) am
  have cp' := O.toSubring.mul_mem (O.pow_mem ke 2) am
  have cg := O.toSubring.mul_mem (O.pow_mem ke 5) (O.pow_mem am 2)
  have cb := O.toSubring.mul_mem (O.pow_mem ke 6) (O.toSubring.mul_mem three (O.pow_mem am 2))
  obtain ⟨i,top⟩ := dir.2.2.2
  have z := equations66 ρ y r0 r1 r17 r18 r19 r20 r21 r22 r23 r25 r26 r27 r28 nz q2
    (test row66P0 (by decide) (by decide) (by decide) cp (P 0 (by decide)) pass66P0)
    (test row66P1 (by decide) (by decide) (by decide) cp (P 1 (by decide)) pass66P1)
    (test row66P2 (by decide) (by decide) (by decide) cp (P 2 (by decide)) pass66P2)
    (test row66P3 (by decide) (by decide) (by decide) cp' (P 3 (by decide)) pass66P3)
    (test row66H0 (by decide) (by decide) (by decide) c1 (H 0 (by decide)) pass66H0)
    (test row66H1 (by decide) (by decide) (by decide) c1 (H 1 (by decide)) pass66H1)
    (test row66H2 (by decide) (by decide) (by decide) c1 (H 2 (by decide)) pass66H2)
    (test row66G0 (by decide) (by decide) (by decide) cg (G 0 (by decide)) pass66G0)
    (test row66B0 (by decide) (by decide) (by decide) cb (L 0 (by decide)) t0)
    (test row66B1 (by decide) (by decide) (by decide) cb (L 1 (by decide)) t1) i
  exact zero_ne_one (z.symm.trans top)

end QSR.Integration.Ord.AxisField.Fast
