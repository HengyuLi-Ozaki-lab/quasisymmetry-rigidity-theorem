import AdjustBJ
import TrimBJ
import ExactBJ
import ApplyGBJ
import ApplyBBJ
import ApplyCBJ
import ApplyFBJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB

variable {O : ValuationSubring K} {σ ω : ℕ → K} {ρ θ : K} {n k : ℕ} {p q : Form65}

noncomputable def skip : Form65 → Bool :=
  @Form65.rec (fun _ => Bool) (fun _ => true) (fun j => decide (j≠18))
    (fun _ _ x y => x && y) (fun _ _ x y => x && y)

theorem skip_eval (eq : ∀ j, j≠18 → ω j=σ j) (p : Form65) (t : skip p=true) :
    p.eval ω=p.eval σ := by
  induction p with
  | lit => rfl
  | atom j => exact eq j (of_decide_eq_true t)
  | add p q a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp t
    rw [add_evalBB,add_evalBB,a u,b v]
  | mul p q a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp t
    rw [mul_evalBB,mul_evalBB,a u,b v]

theorem Band.nr13 (e : Band O σ ρ θ) : σ 13≠0 :=
  right_ne_zero_of_mul (right_ne_zero_of_mul e.ncore)

theorem Band.bound13 (e : Band O σ ρ θ) (c : Stage O (ρ^2) σ) : ρ/σ 13∈O := by
  have m := O.toSubring.mul_mem (as_member e.revbalance)
    (O.toSubring.mul_mem (ofNat_mem O.toSubring 2)
      (O.toSubring.mul_mem (O.toSubring.mul_mem (c.mem 2) (c.mem 0)) (c.mem 14)))
  have eq : ρ/(2*coreBB σ)*(2*(σ 2*σ 0*σ 14))=ρ/σ 13 := by
    rw [div_mul_eq_mul_div]
    apply (div_eq_div_iff e.ncore e.nr13).mpr
    unfold coreBB
    ring
  rwa [eq] at m

theorem takeout {u b x : K} (nr : ρ≠0) (nu : u≠0) (nt : θ≠0)
    (c : ρ/u∈O)
    (a : Tiny134 O (θ^k*ρ^(n+2)) x) (eq : x=θ^k*(u^n*b)) :
    Tiny134 O (u^2) b := by
  have z := smulW1f a (O.pow_mem c (n+2))
  rw [eq,mul_div_mul_left _ _ (pow_ne_zero _ nt),div_pow,
    div_mul_div_cancel₀ (pow_ne_zero _ nr),pow_add u,mul_div_mul_left _ _ (pow_ne_zero _ nu)] at z
  exact z

theorem Band.compress (e : Band O σ ρ θ) (c : Stage O (ρ^2) σ)
    (a : Tiny134 O (θ^k*ρ^(n+2)) (p.eval σ))
    (s : skip p=true)
    (test : exactBF (subHW1j (mapForm liftII p) (.mul (powHW1j (.atom 18) k)
      (.mul (powHW1j (.atom 13) n) q)))=true) :
    Tiny134 O (σ 13^2) (q.eval (adjust σ ρ θ)) := by
  have b := evalEq (σ:=adjust σ ρ θ) c.frame.sq test
  rw [evalSubst,skip_eval e.exact _ s,mul_evalBB,mul_evalBB,powHW1j_evalBB,powHW1j_evalBB,atom_evalBB,
    atom_evalBB] at b
  exact takeout e.nr e.nr13 e.nt (e.bound13 c) a b

structure Core (O : ValuationSubring K) (ω : ℕ → K) : Prop where
  g : Tiny134 O (ω 13^2) (bodyG.eval ω)
  b : Tiny134 O (ω 13^2) (bodyB.eval ω)
  c : Tiny134 O (ω 13^2) (bodyC.eval ω)
  f : Tiny134 O (ω 13^2) (bodyF.eval ω)

theorem Short.core (a : Short O σ ρ θ) (e : Band O σ ρ θ) (c : Stage O (ρ^2) σ) :
    Core O (adjust σ ρ θ) :=
  ⟨e.compress (n:=2) c a.g (by decide +kernel) liftG,
   e.compress (n:=4) c a.b (by decide +kernel) liftB,
   e.compress (n:=6) c a.c (by decide +kernel) liftC,
   e.compress (n:=7) c a.f (by decide +kernel) liftF⟩

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
