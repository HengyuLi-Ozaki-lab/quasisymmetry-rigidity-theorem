import TableTQ
import DeepGTQ
import ExtraTQ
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
namespace CommonTQ
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL Normal0as
open Scale0at (deriv)
variable {χ t : ℂ} {r : Remaining}
variable {s z : K} {j : ℕ} {d A B₀ C V₀ : ResidueField O}

open CommonTF (coeff frame_x)
open Taylor0av (track prod sc power)
variable {v u0 l τ : ℕ→ResidueField O}

open Taylor0av (prod sc power shift eul)
variable {F : Type} [Field F]
noncomputable def image (α : ℕ→ℕ→F) : Expr68→ℕ→F :=
  @Expr68.rec (fun _ => ℕ→F) α (fun n => sc (n:F)) (fun _ a => -a)
    (fun _ _ a b => prod a b) (fun _ _ a b => a+b) (fun _ n a => power a n)

noncomputable def flowV (L v u t : ℕ→F) : ℕ→F :=
  let a := sc (L 2)
  let b := sc (L 3)
  let l := sc (L 4)
  prod (v-sc 1-prod (prod a b) (power shift 2)) (power u 2)+
    prod (prod (prod a (prod l shift-prod (sc 2) t)) (power shift 3)) u -
      prod (power a 2) (power shift 6)

noncomputable def flowU (v u x : ℕ→F) : ℕ→F :=
  prod v (eul u)-prod (prod (sc 2) (v+x)) u

noncomputable def tailShape (u : ℕ→F) (Δ : F) : ℕ→F :=
  prod (prod (power shift 3) (power u 2)) (sc Δ)

structure Laws (L v U x t : ℕ→F) (Δ χ η : F) : Prop where
  v0 : v 0=1
  u0 : U 0=χ
  x0 : x 0= -1
  t0 : t 0=η
  sp : flowV L v U t=0
  mt : flowU v U x=0
  R : image (table L v U x t) exactR=0
  H : image (table L v U x t) exactH=0
  G : ∀ i<6, image (table L v U x t) exactG i=0
  F3 : ∀ i<4, (image (table L v U x t) exactF+tailShape U Δ) i=0

theorem image_ok {D : Derivation ℂ K K} {σ : ℕ→K} {α : ℕ→ℕ→ResidueField O}
    (co : ConstantsIn O) (v : ∀ i, σ i∈intrinsic h ∧ Taylor0av.Jet O D (σ i) (α i))
    (e : Expr68) :
    e.read σ∈intrinsic h ∧ Taylor0av.Jet O D (e.read σ) (image α e) := by
  induction e with
  | atom i => exact v i
  | lit n => exact ⟨natCast_mem (intrinsic h).toSubring _,Taylor0av.natural co _⟩
  | neg _ a => exact ⟨neg_mem a.1,a.2.neg⟩
  | mul _ _ a b => exact ⟨mul_mem a.1 b.1,a.2.mul b.2⟩
  | add _ _ a b => exact ⟨add_mem a.1 b.1,a.2.add b.2⟩
  | pow _ n a => exact ⟨pow_mem a.1 n,a.2.pow co n⟩

end CommonTQ
end QSR.Integration.Ord.AxisField.Lower
