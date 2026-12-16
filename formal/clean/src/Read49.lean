import Residue49

/-! The actual physical second curl, read via the analytic coordinates of A4. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable (h : Ready u m) (r : Remaining)

theorem coordinates :
    let T := realBridge h
    T.rel (fun s => Lead.k (low m s.val)) (k h) ∧
    T.rel (fun s => Lead.j (low m s.val)) (j h) ∧
    T.rel (fun s => Lead.d (low m s.val)) (δ (k h)) ∧
    T.rel (fun s => Lead.e (low m s.val)) (δ (j h)) ∧
    T.rel (fun s => Lead.i (low m s.val)) (δ (δ (k h))) ∧
    T.rel (fun s => Lead.f (low m s.val)) (δ (δ (j h))) := by
  intro T
  have a : T.rel (fun s => Lead.k (low m s.val)) (k h) :=
    ⟨curvature h,rfl,fun _ => rfl⟩
  have b : T.rel (fun s => Lead.j (low m s.val)) (j h) :=
    ⟨shear h,rfl,fun _ => rfl⟩
  have step {F G : ℝ → ℝ} {x : K}
      (p : T.rel (fun s => F s.val) x) (q : ∀ t, HasDerivAt F (G t) t) :
      T.rel (fun s => G s.val) (δ x) := by
    have eq : m.D (fun s => F s.val) = fun s => G s.val :=
      funext fun s => (m.D_restrict F s).trans (q s.val).deriv
    rw [← eq]
    exact real_rate h p
  have d := step (G:=fun t => Lead.d (low m t)) a (fun t => (Lead.components h t).1)
  have e := step (G:=fun t => Lead.e (low m t)) b (fun t => (Lead.components h t).2.1)
  exact ⟨a,b,d,e,step (G:=fun t => Lead.i (low m t)) d
    (fun t => (Lead.components h t).2.2.1),step (G:=fun t => Lead.f (low m t)) e
    (fun t => (Lead.components h t).2.2.2)⟩

theorem physical_rate (rows : FieldRows h r) {x y : K}
    (tx : (realBridge h).rel (fun s => Lead.total (Lead.par m r) (low m s.val)) x)
    (ty : (realBridge h).rel (fun s => Lead.remainder (Lead.par m r) (low m s.val)) y) :
    y + δ x = 0 := by
  apply (realBridge h).vanish ((realBridge h).add ty (real_rate h tx))
  intro s
  let c := Lead.par m r
  have sm := Lead.rate h s.val (Lead.sm_total (c:=c) m.a_ne
    (show Lead.k (low m s.val) ≠ 0 from (Pivot.positive h s.val).ne'))
  change Lead.remainder c (low m s.val) + m.D (fun t => Lead.total c (low m t.val)) s = 0
  rw [m.D_restrict (fun t => Lead.total c (low m t)) s,sm.deriv]
  exact ((actual_R m r s).trans (Lead.scalar_derivative r h s)).symm.trans
    (congrFun (corrected_zero m ((rows_iff_field h r).mpr rows)).1 s.val)

end QSR.Integration.Ord.AxisField.Fast
