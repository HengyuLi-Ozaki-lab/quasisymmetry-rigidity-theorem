import RawRTO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTO
open FaceZ





open CommonTL Time0s Time0t CommonTN

open EndW0r
noncomputable def fields (m : Mark Ω B Ψ) (r : Remaining) (t c z : ℝ) (i : ℕ) : ℝ :=
    if i=0 then m.a else
    if i=1 then m.b else
    if i=2 then m.lam else
    if i=3 then r.K₀ else
    if i=4 then (r.p₂ 0) else
    if i=5 then (r.p₂ 1) else
    if i=6 then (r.p₂ 2) else
    if i=7 then (r.m₂ 0) else
    if i=8 then (r.m₂ 1) else
    if i=9 then (r.m₂ 2) else
    if i=10 then (r.f₃ 0) else
    if i=11 then (r.f₃ 1) else
    if i=12 then (r.f₃ 2) else
    if i=13 then (r.f₃ 3) else
    if i=14 then r.n₂ else
    if i=15 then t else
    if i=16 then c else
    if i=17 then z else 0

noncomputable def stage (h : Ready u m) (r : Remaining) (t c z : ℝ) (i : ℕ) : K :=
  if i=18 then U₀ h else if i=19 then -mass h else realInclusion (fields m r t c z i)

noncomputable def fixed : Expr68 → Expr68 :=
  @Expr68.rec (fun _ => Expr68)
    (fun i => if i=18 then .lit 0 else if i=19 then .lit 0 else .atom i)
    .lit (fun _ a => .neg a) (fun _ _ a b => .mul a b) (fun _ _ a b => .add a b)
    (fun _ n a => .pow a n)

theorem fixed_read (h : Ready u m) (r : Remaining) (t c z : ℝ) (p : Expr68) :
    (fixed p).read (stage h r t c z)=realInclusion (p.read (fields m r t c z)) := by
  induction p with
  | atom i =>
    change Expr68.read (stage h r t c z) (if i=18 then .lit 0 else if i=19 then .lit 0 else .atom i)=realInclusion (fields m r t c z i)
    by_cases a : i=18
    · subst i
      change ((0:ℕ):K)=realInclusion 0
      rw [Nat.cast_zero,map_zero]
    by_cases b : i=19
    · subst i
      change ((0:ℕ):K)=realInclusion 0
      rw [Nat.cast_zero,map_zero]
    rw [if_neg a,if_neg b]
    change stage h r t c z i=_
    rw [stage,if_neg a,if_neg b]
  | lit i => exact (map_natCast realInclusion i).symm
  | neg f u => exact (congrArg Neg.neg u).trans (map_neg realInclusion _).symm
  | add _ _ u v => exact (congrArg₂ (·+·) u v).trans (map_add realInclusion _ _).symm
  | mul _ _ u v => exact (congrArg₂ (·*·) u v).trans (map_mul realInclusion _ _).symm
  | pow _ n u => exact (congrArg (·^n) u).trans (map_pow realInclusion _ n).symm

noncomputable def plug (i : ℕ) : Expr68 :=
    if i=0 then (.atom 18) else
    if i=1 then (.atom 0) else
    if i=2 then (.atom 1) else
    if i=3 then (.atom 2) else
    if i=4 then (.atom 3) else
    if i=5 then (.atom 4) else
    if i=6 then (.lit 0) else
    if i=7 then (.atom 6) else
    if i=8 then (.atom 7) else
    if i=9 then (.atom 8) else
    if i=10 then (.atom 9) else
    if i=11 then (.atom 10) else
    if i=12 then (.atom 11) else
    if i=13 then (.atom 12) else
    if i=14 then (.atom 13) else
    if i=15 then (.atom 14) else
    if i=16 then (.mul (.neg (.lit 1)) (.atom 19)) else
    if i=17 then (.atom 19) else
    if i=18 then (.add (.mul (.lit 2) (.pow (.atom 0) 2)) (.add (.mul (.atom 16) (.pow (.atom 18) 3)) (.mul (.mul (.neg (.lit 1)) (.atom 18)) (.mul (.atom 17) (.atom 0))))) else
    if i=19 then (.add (.mul (.neg (.lit 8)) (.mul (.atom 19) (.pow (.atom 0) 2))) (.add (.mul (.mul (.lit 2) (.atom 19)) (.mul (.atom 16) (.pow (.atom 18) 3))) (.mul (.mul (.lit 2) (.atom 18)) (.mul (.atom 19) (.mul (.atom 17) (.atom 0)))))) else
    if i=20 then (.add (.add (.add (.mul (.neg (.lit 48)) (.pow (.atom 0) 4)) (.mul (.lit 6) (.mul (.pow (.atom 18) 6) (.pow (.atom 16) 2)))) (.add (.mul (.mul (.neg (.lit 32)) (.atom 1)) (.mul (.pow (.atom 18) 2) (.pow (.atom 0) 3))) (.mul (.mul (.neg (.lit 6)) (.pow (.atom 18) 2)) (.mul (.pow (.atom 17) 2) (.pow (.atom 0) 2))))) (.add (.add (.mul (.mul (.lit 24) (.atom 16)) (.mul (.pow (.atom 18) 3) (.pow (.atom 0) 2))) (.mul (.mul (.lit 48) (.atom 18)) (.mul (.atom 17) (.pow (.atom 0) 3)))) (.add (.mul (.mul (.neg (.lit 4)) (.atom 0)) (.mul (.atom 1) (.mul (.atom 16) (.pow (.atom 18) 5)))) (.mul (.mul (.lit 4) (.atom 17)) (.mul (.atom 1) (.mul (.pow (.atom 18) 3) (.pow (.atom 0) 2))))))) else
    if i=21 then (.add (.atom 0) (.mul (.atom 18) (.atom 15))) else
    if i=22 then (.mul (.neg (.lit 2)) (.mul (.atom 19) (.atom 0))) else
    if i=23 then (.add (.add (.mul (.neg (.lit 8)) (.pow (.atom 0) 3)) (.mul (.mul (.neg (.lit 4)) (.atom 1)) (.mul (.pow (.atom 18) 2) (.pow (.atom 0) 2)))) (.add (.mul (.mul (.lit 2) (.atom 0)) (.mul (.atom 16) (.pow (.atom 18) 3))) (.mul (.mul (.lit 6) (.atom 18)) (.mul (.atom 17) (.pow (.atom 0) 2))))) else
    if i=24 then (.add (.mul (.lit 48) (.mul (.atom 19) (.pow (.atom 0) 3))) (.add (.mul (.mul (.neg (.lit 24)) (.atom 18)) (.mul (.atom 19) (.mul (.atom 17) (.pow (.atom 0) 2)))) (.mul (.mul (.lit 8) (.atom 19)) (.mul (.atom 1) (.mul (.pow (.atom 18) 2) (.pow (.atom 0) 2)))))) else (.lit 0)

noncomputable def transfer : Expr68 := (.add (.add (.pow (.atom 19) 2) (.pow (.atom 0) 2)) (.add (.mul (.neg (.lit 1)) (.mul (.atom 16) (.pow (.atom 18) 3))) (.add (.mul (.atom 0) (.mul (.atom 1) (.pow (.atom 18) 2))) (.mul (.mul (.neg (.lit 1)) (.atom 18)) (.mul (.atom 17) (.atom 0))))))

noncomputable def skew : Expr68 := (.mul (.mul (.lit 36) (.atom 19)) (.mul (.atom 0) (.mul (.pow (.atom 18) 5) (.add (.mul (.atom 0) (.atom 11)) (.add (.mul (.neg (.lit 1)) (.mul (.atom 1) (.atom 13))) (.mul (.neg (.lit 3)) (.mul (.atom 0) (.atom 8))))))))

variable {t c z : ℝ} {r : Remaining}

structure Sheet (h : Ready u m) (t c z : ℝ) : Prop where
  norm : (-mass h)^2=(U₀ h)^3*realInclusion c-(U₀ h)^2*realInclusion m.a*realInclusion m.b+
    U₀ h*realInclusion z*realInclusion m.a-(realInclusion m.a)^2
  du : δ (U₀ h)=2*(-mass h)
  dy : δ (-mass h)=3*(U₀ h)^2*realInclusion c-2*U₀ h*realInclusion m.a*realInclusion m.b+
    realInclusion z*realInclusion m.a
  xs : U₀ h*X h= -mass h
  ts : U₀ h*torque h=U₀ h*realInclusion t+realInclusion m.a

theorem sheet {c : ℝ} (u : Profile h r c t) (nw : W h≠0) :
    Sheet h t (1/c) ((m.lam-2*t)/2) := by
  have un : U₀ h≠0 := pow_ne_zero _ (inc_ne (curvature_nonzero h))
  have n : realInclusion c≠0 := (map_ne_zero _).mpr u.nc
  have y : -mass h≠0 := neg_ne_zero.mpr (mul_ne_zero un nw)
  have flow : δ (U₀ h)=2*(-mass h) := by rw [u.speed];ring
  have law := u.law
  rw [flow] at law
  have norm : (-mass h)^2=(U₀ h)^3*realInclusion (1/c)-(U₀ h)^2*realInclusion m.a*realInclusion m.b+
      U₀ h*realInclusion ((m.lam-2*t)/2)*realInclusion m.a-(realInclusion m.a)^2 := by
    rw [map_div₀,map_one,map_div₀,map_sub,map_mul,map_ofNat]
    rw [show q68 h=realInclusion m.a*realInclusion m.b from rfl] at law
    linear_combination law/4
  refine ⟨norm,flow,?_,?_,?_⟩
  · have d := congrArg δ norm
    simp only [map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,realD,
      Nat.cast_ofNat,nsmul_eq_mul,smul_eq_mul,pow_one,flow] at d
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:K)≠0) y)
    linear_combination d
  · rw [Time0t.du] at flow
    linear_combination flow/2
  · rw [u.turn_t,mul_add,mul_div_cancel₀ _ un]

end CommonTO
end QSR.Integration.Ord.AxisField.Lower
