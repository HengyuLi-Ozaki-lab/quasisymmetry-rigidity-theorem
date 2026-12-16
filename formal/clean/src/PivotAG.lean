import CodePAG
import CodeHAG
import CodeGAG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAG
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

section generic
variable {F : Type} [_root_.Field F]
noncomputable def normP (a t p s u q Q n M U : F) :=
  leadP a t p (q+2*p^2) (Q+7*p*q+6*p^3)
    s 1 (n-p) (M-q+n*(n-p))
      (U-Q+M*(n-p)+n*(M-q)+(p+n)*(M-q+n*(n-p))) u

noncomputable def normH (a t p s u q Q n M U : F) :=
  leadH a t p (q+2*p^2) (Q+7*p*q+6*p^3)
    s 1 (n-p) (M-q+n*(n-p))
      (U-Q+M*(n-p)+n*(M-q)+(p+n)*(M-q+n*(n-p))) u

noncomputable def normG (a t p s u q Q n M U : F) :=
  leadG a t p (q+2*p^2) (Q+7*p*q+6*p^3)
    s 1 (n-p) (M-q+n*(n-p))
      (U-Q+M*(n-p)+n*(M-q)+(p+n)*(M-q+n*(n-p))) u

theorem normP_eq (a t p s u q Q n M U e : F) (sq : s^2 = -4*a^2) (eid : s*t*u=e) :
    normP a t p s u q Q n M U = t*s*eqM2g p n e M := by
  unfold normP leadP eqM2g
  linear_combination t^2*p*u*sq - t*p*s*eid

theorem normH_eq (a t p s u q Q n M U e : F) (eid : s*t*u=e) :
    normH a t p s u q Q n M U = 6*a^2*t*
      (2*eqQ2g p n e q Q-md p n e q M U-(n+4)*eqM2g p n e M) := by
  unfold normH leadH eqQ2g eqM2g md
  linear_combination 6*a^2*t*(6*p-q-2*p^2+8)*eid

theorem normG_eq (a t p s u q Q n M U e : F) (sq : s^2 = -4*a^2) (eid : s*t*u=e) :
    normG a t p s u q Q n M U = 2*t*a^2*s*
      (-6*eqB2g p n e q + (12*(q+2*p^2)+78*p-122)*eqM2g p n e M +
       (6*p+52)*(md p n e q M U+(n-p+2)*eqM2g p n e M-2*eqQ2g p n e q Q) +
       (6*n+56)*eqQ2g p n e q Q) := by
  unfold normG leadG eqB2g eqQ2g eqM2g md
  linear_combination 4*t^2*a^2*(115*p+2*(q+2*p^2)-15*p^2)*u*sq -
    4*t*a^2*s*(115*p+2*(q+2*p^2)-15*p^2)*eid
end generic


variable {u₀ v₀ x y : K}

theorem cancel (co : ConstantsIn O) (a : Tiny134 O η (y*x)) (ny : y ≠ 0) (iy : y⁻¹ ∈ O) :
    Tiny134 O η x := by
  have l := a.mul iy
  rwa [←mul_assoc,inv_mul_cancel₀ ny,one_mul] at l

theorem cancelNat (co : ConstantsIn O) (n : ℕ) [NeZero n]
    (a : Tiny134 O η ((n:K)*x)) : Tiny134 O η x := by
  refine cancel co a (Nat.cast_ne_zero.mpr (NeZero.ne _)) ?_
  simpa only [map_inv₀,map_natCast] using co ((n:ℂ)⁻¹)
theorem eliminate {a t p s u q Q n M U e : K} (co : ConstantsIn O)
    (sq : s^2 = -4*a^2) (eid : s*t*u=e)
    (na : a≠0) (ns : s≠0) (nt : t≠0)
    (ia : a⁻¹∈O) (is' : s⁻¹∈O) (it : t⁻¹∈O)
    (ip : p∈O) (iq : q∈O) (im : n∈O)
    (stable : Tiny134 O η (eqM2g p n e M) → Tiny134 O η (md p n e q M U))
    (rp : Tiny134 O η (normP a t p s u q Q n M U))
    (rh : Tiny134 O η (normH a t p s u q Q n M U))
    (rg : Tiny134 O η (normG a t p s u q Q n M U)) :
    Tiny134 O η (eqM2g p n e M) ∧ Tiny134 O η (eqQ2g p n e q Q) ∧
      Tiny134 O η (eqB2g p n e q) := by
  rw [normP_eq _ _ _ _ _ _ _ _ _ _ e sq eid] at rp
  rw [normH_eq _ _ _ _ _ _ _ _ _ _ e eid] at rh
  rw [normG_eq _ _ _ _ _ _ _ _ _ _ e sq eid] at rg
  have P := cancel co rp (mul_ne_zero nt ns) (by
    rw [mul_inv]
    exact O.toSubring.mul_mem it is')
  have dP := stable P
  have ih : (6*a^2*t)⁻¹ ∈ O := by
    have k : (6:K)⁻¹∈O := by simpa only [map_inv₀,map_ofNat] using co ((6:ℂ)⁻¹)
    rw [mul_inv,mul_inv,←inv_pow]
    exact O.toSubring.mul_mem (O.toSubring.mul_mem k
      (O.toSubring.pow_mem ia 2)) it
  have ig : (2*t*a^2*s)⁻¹ ∈ O := by
    have k : (2:K)⁻¹∈O := by simpa only [map_inv₀,map_ofNat] using co ((2:ℂ)⁻¹)
    rw [mul_inv,mul_inv,mul_inv,←inv_pow]
    exact O.toSubring.mul_mem (O.toSubring.mul_mem
      (O.toSubring.mul_mem k it) (O.toSubring.pow_mem ia 2)) is'
  have H := cancel co rh (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 na)) nt) ih
  have G := cancel co rg (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero nt) (pow_ne_zero 2 na)) ns) ig
  have num (j : ℕ) : (j:K) ∈ O := natCast_mem O.toSubring j
  have h1 : n+4 ∈ O := O.toSubring.add_mem im (num 4)
  have R : Tiny134 O η (eqQ2g p n e q Q) := by
    apply cancelNat co 2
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
  exact ⟨P,R,cancel co L (by norm_num) i⟩


end QSR.Integration.Ord.AxisField.Lower.OriginAG
