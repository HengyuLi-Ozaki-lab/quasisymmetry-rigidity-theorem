import CurveI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CubicI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 200000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

variable {a b r z x y N : K} {A U C : ResidueField O}
open ScaleI

theorem principal (small : Reduces O (N*η) 0) (p : Span O η η x) :
    Reduces O (N*x) 0 := by
  obtain ⟨c,d,mc,md,rfl⟩ := p
  rw [mul_add,←mul_assoc,←mul_assoc]
  simpa only [zero_add] using (smulW1f small mc).add (smulW1f small md)

theorem transfer (small : Reduces O (N*η) 0) (p : Span O η η (x-y))
    (ry : Reduces O (N*y) A) : Reduces O (N*x) A := by
  have h := (principal small p).add ry
  rwa [mul_sub,sub_add_cancel,zero_add] at h

theorem flow (co : ConstantsIn O) (ne : η≠0)
    (rz : Reduces O z n) (nn : n≠0) (rr : Reduces O r 0)
    (dd : η*δ (4*z^2*r)=(2-z)*(4*z^2*r+4*z)-4*(η*δ z))
    (hm : eqM2g (x-2) z (4*z^2*r+4*z) (η*δ z)/η∈O) :
    Span O η η (η*δ z-gz z r x) ∧ Span O η η (η*δ r-gr z r x) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have p : Span O η η (η*δ z-gz z r x) := by
    apply Span.kill (x:=4) _ four (by norm_num)
    convert Span.left hm ne using 1
    unfold eqM2g gz
    ring
  refine ⟨p,?_⟩
  apply Span.kill _ (four.mul (rz.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero _ nn))
  have mr := as_member rr
  have mz := as_member rz
  have mv : -(8*z*r+4)∈O := by
    repeat' first | assumption | exact O.one_mem | exact O.zero_mem |
      (exact ofNat_mem O.toSubring _) | apply O.toSubring.mul_mem | apply O.toSubring.add_mem |
      apply O.toSubring.sub_mem | apply O.toSubring.neg_mem | apply O.toSubring.pow_mem
  convert p.mul mv using 1
  simp only [sq,Derivation.leibniz,smul_eq_mul,Fast.derivative_numeral δ 4] at dd
  unfold gr gz
  linear_combination dd

theorem dev (z r η : K) :
    η*δ (px z r) = dpx z r (η*δ z) (η*δ r) ∧
    η*δ (py z r) = dpy z r (η*δ z) (η*δ r) ∧
    η*δ (r^3) = 3*r^2*(η*δ r) := by
  have h1 : δ (1:K)=0 := by simpa using δ.map_natCast 1
  simp only [h1,px,py,dpx,dpy,pow_succ,pow_zero,mul_one,Derivation.leibniz,
    smul_eq_mul,map_add,map_neg,map_sub,Fast.derivative_numeral δ 6,
    Fast.derivative_numeral δ 2,Fast.derivative_numeral δ 12,Fast.derivative_numeral δ 24]
  exact ⟨by ring,by ring,by ring⟩

end QSR.Integration.Ord.AxisField.Lower.CubicI
