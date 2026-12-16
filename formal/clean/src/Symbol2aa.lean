import Final2aa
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


section generic
variable {F : Type} [_root_.Field F]
noncomputable def md (p n e q M U : F) :=
  4*U-(2-n)*e*p-e*q+8*n*M+4*M*p+4*n*q-8*M

noncomputable def termP (a t p s z q Q n M U : F) :=
  firstP2j a 0 0 0 t 0 0 0 0 p (q+2*p^2) (Q+7*p*q+6*p^3)
    s z (z*(n-p)) (z*(M-q+n*(n-p)))
      (z*(U-Q+M*(n-p)+n*(M-q)+(p+n)*(M-q+n*(n-p))))
noncomputable def termH (a t p s z q Q n M U : F) :=
  firstH2j a 0 0 0 t 0 0 0 0 p (q+2*p^2) (Q+7*p*q+6*p^3)
    s z (z*(n-p)) (z*(M-q+n*(n-p)))
      (z*(U-Q+M*(n-p)+n*(M-q)+(p+n)*(M-q+n*(n-p))))
noncomputable def termG (a t p s z q Q n M U : F) :=
  firstG2j a 0 0 0 t 0 0 0 0 p (q+2*p^2) (Q+7*p*q+6*p^3)
    s z (z*(n-p)) (z*(M-q+n*(n-p)))
      (z*(U-Q+M*(n-p)+n*(M-q)+(p+n)*(M-q+n*(n-p))))

theorem termP_eq (a t p s z q Q n M U e : F) (sq : s^2 = -4*a^2) (eid : s*t=z*e) :
    termP a t p s z q Q n M U = t*s*z*eqM2g p n e M := by
  unfold termP firstP2j eqM2g
  linear_combination t^2*p*sq - t*p*s*eid

theorem termH_eq (a t p s z q Q n M U e : F) (eid : s*t=z*e) :
    termH a t p s z q Q n M U = 6*a^2*t*z*
      (2*eqQ2g p n e q Q-md p n e q M U-(n+4)*eqM2g p n e M) := by
  unfold termH firstH2j eqQ2g eqM2g md
  linear_combination 6*a^2*t*(6*p-q-2*p^2+8)*eid

theorem termG_eq (a t p s z q Q n M U e : F) (sq : s^2 = -4*a^2) (eid : s*t=z*e) :
    termG a t p s z q Q n M U = 2*t*a^2*s*z*
      (-6*eqB2g p n e q + (12*(q+2*p^2)+78*p-122)*eqM2g p n e M +
       (6*p+52)*(md p n e q M U+(n-p+2)*eqM2g p n e M-2*eqQ2g p n e q Q) +
       (6*n+56)*eqQ2g p n e q Q) := by
  unfold termG firstG2j eqB2g eqQ2g eqM2g md
  linear_combination 4*t^2*a^2*(115*p+2*(q+2*p^2)-15*p^2)*sq -
    4*t*a^2*s*(115*p+2*(q+2*p^2)-15*p^2)*eid
end generic

end QSR.Integration.Ord.AxisField.Lower.Force2aa
