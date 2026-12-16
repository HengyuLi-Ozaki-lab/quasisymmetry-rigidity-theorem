import FinalW4d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {A a t d w p g T μ ν Y s L N : K} {y : ResidueField O}

theorem weightIdentity (nt : t ≠ 0) (ng : g ≠ 0) (na : A ≠ 0) (nd : d ≠ 0)
    (np : 1+p ≠ 0)
    (dy : Y = t*(T-μ-ν)/((1+p)^2*(A*d))) :
    A*(d*(g*(1+p))^2*(Y/(t*g^2)-a*w)) =
      T-A*(a*d*w)*(g*(1+p))^2-(μ+ν) := by
  rw [dy]
  field_simp [na,nd,ng,nt,np]
  ring

theorem clean (nt : t ≠ 0) (na : A ≠ 0) (ma : A ∈ O)
    (sg : Reduces O g (-1)) (sp : Reduces O p 0) (sd : Reduces O d y) (ny : y ≠ 0)
    (bt : t/s ∈ O) (ba : A/s ∈ O) (ml : L ∈ O) (mn : N ∈ O)
    (dy : Y = t*(T-μ-ν)/((1+p)^2*(A*d)))
    (gap : Tiny134 O (A*s) (T-A*(a*d*w)*(g*(1+p))^2-(μ+ν)-A*(A*L+t*N))) :
    Tiny134 O s (Y/(t*g^2)-a*w-(A*L+(t*g^2)*N)/d) := by
  have nd := sd.nonzero ny
  have ng := sg.nonzero (neg_ne_zero.mpr one_ne_zero)
  have op : Reduces O (1+p) 1 := by simpa using (Reduces.one O).add sp
  have np := op.nonzero one_ne_zero
  have su : Reduces O ((g*(1+p))^2) 1 := by simpa using (sg.mul op).pow 2
  have sc : Reduces O (d*(g*(1+p))^2) y := by simpa using sd.mul su
  rw [← weightIdentity nt ng na nd np dy,← mul_sub] at gap
  have gap' : Tiny134 O s (d*(g*(1+p))^2*(Y/(t*g^2)-a*w)-(A*L+t*N)) := by
    unfold Tiny134 at gap
    rwa [mul_div_mul_left _ _ na] at gap
  have e : Reduces O (1-(g*(1+p))^2) 0 := by simpa using (Reduces.one O).sub su
  have f : Reduces O (1-(g*(1+p))^2*g^2) 0 := by
    simpa using (Reduces.one O).sub (su.mul (sg.pow 2))
  apply Tiny134.cancel _ sc ny
  have h := (gap'.add ((smallW4a e ba).mul ml)).add ((smallW4a f bt).mul mn)
  convert h using 1
  field_simp [nd]
  ring

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

