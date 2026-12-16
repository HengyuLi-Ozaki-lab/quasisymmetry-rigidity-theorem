import Weak2aa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Force2aa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


theorem eliminate {a t p s z q Q n M U e : K} (co : ConstantsIn O)
    (sq : s^2 = -4*a^2) (eid : s*t=z*e)
    (na : a≠0) (ns : s≠0) (nt : t≠0) (nz : z≠0)
    (ia : a⁻¹∈O) (is' : s⁻¹∈O) (it : t⁻¹∈O) (iz : z⁻¹∈O)
    (ip : p∈O) (iq : q∈O) (im : n∈O)
    (stable : Weak O η (eqM2g p n e M) → Weak O η (md p n e q M U))
    (rp : Weak O η (termP a t p s z q Q n M U))
    (rh : Weak O η (termH a t p s z q Q n M U))
    (rg : Weak O η (termG a t p s z q Q n M U)) :
    Weak O η (eqM2g p n e M) ∧ Weak O η (eqQ2g p n e q Q) ∧
      Weak O η (eqB2g p n e q) := by
  rw [termP_eq _ _ _ _ _ _ _ _ _ _ e sq eid] at rp
  rw [termH_eq _ _ _ _ _ _ _ _ _ _ e eid] at rh
  rw [termG_eq _ _ _ _ _ _ _ _ _ _ e sq eid] at rg
  have P := rp.cancel (mul_ne_zero (mul_ne_zero nt ns) nz) (by
    rw [mul_inv,mul_inv]
    exact O.toSubring.mul_mem (O.toSubring.mul_mem it is') iz)
  have dP := stable P
  have ih : (6*a^2*t*z)⁻¹ ∈ O := by
    have k : (6:K)⁻¹∈O := by simpa only [map_inv₀,map_ofNat] using co ((6:ℂ)⁻¹)
    rw [mul_inv,mul_inv,mul_inv,←inv_pow]
    exact O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem k
      (O.toSubring.pow_mem ia 2)) it) iz
  have ig : (2*t*a^2*s*z)⁻¹ ∈ O := by
    have k : (2:K)⁻¹∈O := by simpa only [map_inv₀,map_ofNat] using co ((2:ℂ)⁻¹)
    rw [mul_inv,mul_inv,mul_inv,mul_inv,←inv_pow]
    exact O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem
      (O.toSubring.mul_mem k it) (O.toSubring.pow_mem ia 2)) is') iz
  have H := rh.cancel (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 na)) nt) nz) ih
  have G := rg.cancel (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero nt) (pow_ne_zero 2 na)) ns) nz) ig
  have num (j : ℕ) : (j:K) ∈ O := natCast_mem O.toSubring j
  have h1 : n+4 ∈ O := O.toSubring.add_mem im (num 4)
  have R : Weak O η (eqQ2g p n e q Q) := by
    apply Weak.cancelNat co 2
    have A := (H.add (P.mul h1)).add dP
    rw [sub_add_cancel,sub_add_cancel] at A
    simpa only [Nat.cast_ofNat] using A
  have h2 : n-p+2∈O := O.toSubring.add_mem (O.toSubring.sub_mem im ip) (num 2)
  have h3 : 12*(q+2*p^2)+78*p-122∈O :=
    O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.mul_mem (num 12)
      (O.toSubring.add_mem iq (O.toSubring.mul_mem (num 2) (O.toSubring.pow_mem ip 2))))
        (O.toSubring.mul_mem (num 78) ip)) (num 122)
  have h4 : 6*p+52∈O := O.toSubring.add_mem (O.toSubring.mul_mem (num 6) ip) (num 52)
  have h5 : 6*n+56∈O := O.toSubring.add_mem (O.toSubring.mul_mem (num 6) im) (num 56)
  have H' := (dP.add (P.mul h2)).sub (R.mul (show (2:K)∈O from num 2))
  have L := ((G.sub (R.mul h5)).sub (H'.mul h4)).sub (P.mul h3)
  rw [add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right] at L
  have i : (-6:K)⁻¹∈O := by simpa only [map_inv₀,map_neg,map_ofNat] using co ((-6:ℂ)⁻¹)
  exact ⟨P,R,L.cancel (by norm_num) i⟩

end QSR.Integration.Ord.AxisField.Lower.Force2aa
