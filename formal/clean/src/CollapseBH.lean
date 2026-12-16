import CoupleBH
import NewBL
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {η : K} {co : ConstantsIn O}

variable {v w : ℕ → K}

noncomputable def lowUse : Form65 → Bool :=
  @Form65.rec (fun _ => Bool) (fun _ => true) (fun j => decide (j<15))
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)

theorem evalLow (s : ∀ j, j<15 → EqualAt O θ (v j) (w j))
    (p : Form65) (h : lowUse p=true) : EqualAt O θ (p.eval v) (p.eval w) := by
  induction p with
  | lit n => exact EqualAt.same (intCast_mem O.toSubring n)
  | atom j => exact s j (of_decide_eq_true h)
  | add x y a b =>
    obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp h
    exact (a i).plus (b j)
  | mul x y a b =>
    obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp h
    exact (a i).times (b j)

theorem Aligned.auxLow (a : Aligned O σ τ) (s : Incoming h O η σ)
    (m : Greatest O θ (decode σ) (decode τ))
    (t : Tight O θ (decode σ) (decode τ)) :
    ∀ j, j<15 → EqualAt O θ (decode σ j) (decode τ j) := by
  intro j l
  refine ⟨s.decMem j,a.bounded j,?_⟩
  by_cases k : wt j=0
  · rw [a.eqZero _ k,sub_self];exact Tiny134.zero140 _ _
  have h : j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by unfold wt at k;split_ifs at k <;> omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact t.d9
  · have z := (a.scale s m).2.mul (s.st.mem 10)
    rwa [←sub_div,mul_div_cancel₀ _ s.nr] at z
  · exact t.d11
  · exact t.d12
  · exact t.d13

theorem tailSlot (v : ℕ → K) (j : ℕ) (h : 15≤j) (l : j≤17) :
    (valForm (lane j)).eval v=v j := by
  have e : lane j=⟨.atom j,.lit 0,.lit 0⟩ := by interval_cases j <;> rfl
  rw [valRead,e]
  simp only [Triple.val,lit_evalHW1j,atom_evalHW1j,Int.cast_zero,mul_zero,add_zero]

theorem Aligned.collapse (a : Aligned O σ τ) (s : Incoming h O η σ)
    (tan : Tangent69 h O η) : False := by
  obtain ⟨θ,m⟩ := a.choose s
  have d := a.lens s m
  have c := a.makeSource s m
  have k := d.invert (a.profiles s) c (c.four tan s.mv)
  have e := a.auxLow s m k
  have x : EqualAt O θ (decode σ 10/σ 10) (decode τ 10/σ 10) :=
    ⟨d.units.near.left,d.units.near.right,(a.scale s m).2⟩
  have eq (j : ℕ) (w : wt j=2) :
      (σ j-τ j)/σ 10^2 =
        (decode σ 10/σ 10)^2*(valForm (lane j)).eval (decode σ)-
        (decode τ 10/σ 10)^2*(valForm (lane j)).eval (decode τ) := by
    have h1 := inflateDiv j (decode σ) (σ 10)
    have h2 := inflateDiv j (decode τ) (σ 10)
    rw [←d.actual,w] at h1
    rw [←d.ref,w] at h2
    rw [sub_div,h1,h2]
  have f (j : ℕ) (w : wt j=2) (l : lowUse (valForm (lane j))=true) :
      Tiny134 O θ ((σ j-τ j)/σ 10^2) := by
    rw [eq _ w]
    exact ((x.pow 2).times (evalLow e _ l)).diff
  have high := c.extras tan s.mv (f 11 rfl (by decide +kernel)) (f 12 rfl (by decide +kernel))
  apply m.impossible
  intro j
  by_cases l : j<15
  · exact (e j l).diff
  by_cases g : j≤17
  · have n : 15≤j := by omega
    have w : wt j=2 := by unfold wt;split_ifs <;> omega
    have t := high j n g
    rw [eq j w,tailSlot _ _ n g,tailSlot _ _ n g] at t
    obtain ⟨_,r,_,nz⟩ := (d.units.pow 2).unit
    exact (x.pow 2).strip r nz (a.bounded j) t
  have w : wt j=0 := by unfold wt;split_ifs <;> omega
  rw [a.eqZero j w,sub_self]; exact Tiny134.zero140 _ _

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
