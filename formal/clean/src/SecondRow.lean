import AffineH
import RegModel
import MatchRows

/-! Identify both ordinary rows on the same genuine mark. The identities
are valid everywhere on the arclength line, also at a zero of the pivot. -/
noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet
open scoped ContDiff

def canonical : SecondModel := fun a b l r =>
  let c : Coeff := ⟨a,b,l,r.K₀,r.p₂⟩
  if ha : a = 0 then nullSecond a b l r
  else ⟨lowerH c r, fun _ hk => sm_lowerH (c:=c) ha hk⟩

def system : Model := model canonical

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (s : ℝ)

theorem measured_W :
    correctedW h r s = Wfun (par m r) r (jet m s) := by
  have hk := (Pivot.positive h s).ne'
  have b := ((sm_baseG (c:=par m r) (y:=low m s) hk).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt s (chain_low h s)
  unfold correctedW Wfun
  rw [b.deriv,match_g h r s,←actual nullSecond r h s]
  rfl

theorem measured_H :
    noFifth h r s = Hfun (par m r) r (jet m s) (top m s) := by
  have eq : correctedW h r = Wfun (par m r) r ∘ jet m := funext (measured_W h r)
  have w := ((sm_Wfun_inf (r:=r) (c:=par m r) (x:=jet m s) m.a_ne
    (Pivot.positive h s)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (jet_deriv h s)
  unfold noFifth
  rw [eq,w.deriv,(first_rate nullSecond r h s).deriv,match_y h r s]
  rfl

theorem fourth_row :
    (system m.a m.b m.lam r).rowH (jet m s) (top m s) = noFifth h r s := by
  have hk : 0 < k (jet m s).1 := Pivot.positive h s
  rw [measured_H,Var.H_affine (par m r) r _ _ m.a_ne hk.ne' (sm_Wfun m.a_ne hk)]
  have same : (system m.a m.b m.lam r).lowH = lowerH (par m r) r := by
    change (canonical m.a m.b m.lam r).rem = _
    simp only [canonical,dif_neg m.a_ne]
    rfl
  rw [Data.rowH,same]
  rfl

theorem fourthRep : FourthRep canonical := by
  intro O F p f v hd he hq m r ready sec ordinary s ord
  exact fourth_row ready r s

include h
theorem both_rows :
    let A := system m.a m.b m.lam r
    A.rowR (jet m s) = R m r s ∧ A.rowH (jet m s) (top m s) = H m r s :=
  ⟨actual canonical r h s,(fourth_row h r s).trans (actual_H h r s canonical).symm⟩

theorem identify : Identification m r (system m.a m.b m.lam r) :=
  ⟨rfl,rfl,fun x _ => (both_rows h r x).1,fun x _ => (both_rows h r x).2⟩

end QSR.Integration.Ord.Lead
