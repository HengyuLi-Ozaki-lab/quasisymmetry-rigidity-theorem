import Reduce61
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h))

include p in
theorem norm_general (rows : FieldRows h r)
    {I A B' : ResidueField O}
    (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I)
    (ha : Reduces O (scaledJet h c.e d.w 4 (k h)) A)
    (hb : Reduces O (scaledJet h c.e d.w 4 (j h)) B') :
    norm57 1 0 (putConstant p.base (m.a:ℂ)) (putConstant p.base (m.b:ℂ))
      (putConstant p.base (m.lam:ℂ)) 1 (residue O c.U) I A (residue O c.V)
      (residue O d.T) B' (residue O c.e) (residue O d.w) = 0 := by
  have small := fourth_small h r p c d hi ha hb _ g_support
  change Reduces O (((δ (k h))⁻¹)^6*(c.e:K)^4*(d.w:K)^2*
    (read55 h r g57-read55 h r form57)) 0 at small
  rw [g57_vanish h r rows,zero_sub,mul_neg,read_g,norm_g] at small
  obtain ⟨a,u,v,t⟩ := first_rates h p c d
  simp only [scaledJet,show 4-1=3 from rfl,show 3/2=1 from rfl,
    show 3-1=2 from rfl,show 2/2=1 from rfl,show 2-1=1 from rfl,
    show 1/2=0 from rfl,pow_one,pow_zero,mul_one] at hi ha hb u v t
  have lift := transport_g p.curv p.shear (p.base.specialize (m.a:ℂ))
    (p.base.specialize (m.b:ℂ)) (p.base.specialize (m.lam:ℂ)) a u hi ha v t hb
    (Reduces.self c.e) (Reduces.self d.w)
  exact neg_eq_zero.mp (lift.neg.unique small)

include p in
theorem field_general (rows : FieldRows h r) :
    d.w = 1 ∧ G61 (residue O c.e) 1 (residue O c.U) (residue O c.V) (residue O d.T) ∧
    ∃ i a b : ResidueField O,
      let z := residue O c.e
      let R := residue O c.U
      let v := residue O c.V
      let t := residue O d.T
      Reduces O (seed58 h c 3 (k h)) i ∧ Reduces O (seed58 h c 4 (k h)) a ∧
      Reduces O (seed58 h c 4 (j h)) b ∧ FirstRow z 1 R v i ∧
      SecondRow z 1 R v i t 1 a ∧ Angular61 z 1 R v i t b := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  obtain ⟨i,hi,fi⟩ := first_pivot h r p c d rows
  obtain ⟨a,b,ha,hb,se,ang⟩ :=
    pair_with_error h r p c d rows hi (y_error h r p c d rows hi)
  have norm := norm_general h r p c d rows hi ha hb
  have nz : putConstant p.base (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have gg := reduce61 nz fi se ang norm
  rcases d.chart with e|⟨low,high⟩
  · rw [e,map_one] at gg fi se ang
    rw [e] at hi ha hb
    simp only [show ((1:O):K) = (1:K) from rfl,jet_one] at hi ha hb
    exact ⟨e,gg,i,a,b,hi,ha,hb,fi,se,ang⟩
  · rw [low,high,map_one] at gg
    exact (finite61 gg).elim


end QSR.Integration.Ord.AxisField.Fast
