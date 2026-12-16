import Data103
/-! First lift of the third limiting motion. Cancel only the factors
with nonzero residue, keeping the common denominator E throughout. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000

theorem liftIII104 {O : ValuationSubring K} (co : ConstantsIn O)
    {T V G B E : K} {t : ResidueField O} (nt : t≠0)
    (rt : Reduces O T t) (rv : Reduces O V 0)
    (rg : Reduces O G (-2*t)) (eqB : B=V+T+G)
    (pm : Reduces O ((V-1)*(2*B+G*T+2*T*(T+1))/E) (j103 (-t) t (-2*t)))
    (gh : Reduces O (G*(V-1)*(B+T)/E) (next103 0 (-t) t (-2*t))) :
    Reduces O ((B+T)/E) (t-2) ∧ Reduces O ((G+2*T)/E) (t-4+5/t) ∧
      Reduces O (V/E) (2-5/t) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have rp := rv.sub (Reduces.one O)
  rw [zero_sub] at rp
  have np : (-1:ResidueField O) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have n := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) nt) np
  have rh : Reduces O ((B+T)/E) (t-2) := by
    have q := gh.div (rg.mul rp) n
    rw [mul_div_assoc (G*(V-1)),mul_div_cancel_left₀ _ ((rg.mul rp).nonzero n)] at q
    convert q using 1
    apply (eq_div_iff n).mpr
    dsimp only [next103,j103]
    ring
  have rm : Reduces O ((2*B+G*T+2*T*(T+1))/E) (t^2-2*t+1) := by
    have q := pm.div rp np
    rw [mul_div_assoc (V-1),mul_div_cancel_left₀ _ (rp.nonzero np)] at q
    convert q using 1
    apply (eq_div_iff np).mpr
    unfold j103
    ring
  have rg' : Reduces O ((G+2*T)/E) (t-4+5/t) := by
    have q := (rm.sub (two.mul rh)).div rt nt
    rw [show (2*B+G*T+2*T*(T+1))/E - 2*((B+T)/E) = T*((G+2*T)/E) by ring,
      mul_div_cancel_left₀ _ (rt.nonzero nt)] at q
    convert q using 1
    apply (eq_div_iff nt).mpr
    rw [add_mul,div_mul_cancel₀ _ nt]
    ring
  refine ⟨rh,rg',?_⟩
  rw [eqB] at rh
  convert rh.sub rg' using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
