import Forms137
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000

theorem pol_zero137 {O : ValuationSubring K} {σ : ℕ → K} {r : ResidueField O}
    (co : ConstantsIn O) (c : Side137 O σ) (rg : Reduces O (σ 1) r)
    (h : Tiny134 O (σ 13^2) (((-4:ℤ):K)*(σ 13*σ 13*pol137.eval σ))) :
    r*(r+2)*(11*r^2+88*r-316)=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have literal (n : ℤ) : Reduces O (n:K) (n:ResidueField O) :=
    ⟨(n:O),map_intCast O.subtype n,map_intCast _ _⟩
  have rp : Reduces O (pol137.eval σ) (r*(r+2)*(11*r^2+88*r-316)) := by
    have e := (rg.mul (rg.add (literal 2))).mul
      ((((literal 11).mul (rg.mul rg)).add ((literal 88).mul rg)).add (literal (-316)))
    convert e using 1
    push_cast
    ring
  unfold Tiny134 at h
  rw [← pow_two, mul_left_comm, mul_div_cancel_left₀ _ (pow_ne_zero 2 c.nz)] at h
  have eq := ((literal (-4)).mul rp).unique h
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

end QSR.Integration.Ord.AxisField.Lower
