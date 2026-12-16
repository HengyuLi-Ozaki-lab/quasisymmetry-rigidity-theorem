import FifthSetup
import FifthFieldLow

/-! The local computations required from the fifth table. The first
two right sides include the mass factor, the last two do not. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor (Agree)
variable (p : AtPoint) (z : High) (e : Extra) (g : ℕ → ℝ)

def fluxVec : Jets := Step.num p (setup p z e g) (pos p z e) (motion p z e)
def rad5 (j : ℕ) :=
  conv p.metric (fluxVec p z e g) (radial (pos p z e)) 5 j - (setup p z e g).rad 5 j
def lon5 (j : ℕ) :=
  conv p.metric (fluxVec p z e g) (motion p z e) 5 j - (setup p z e g).pair 5 j
def vol5 (j : ℕ) :=
  conv dot (motion p z e) (conv cross (dX (pos p z e)) (dY (pos p z e))) 4 j -
    (setup p z e g).vol 4 j
def mag5 : Jets := magnetic p (setup p z e g) (pos p z e) (motion p z e)

def rot5 (j : ℕ) :=
  Step.curl 3 p (pos p z e) (mag5 p z e g) j - (setup p z e g).rot 4 j

theorem pos_low : Agree 4 (pos p z e) (locF p z) := by
  intro n hn j
  simp only [pos,if_neg (show n ≠ 5 by omega)]

theorem motion_low : Agree 4 (motion p z e) (locV p z) := by
  intro n hn j
  simp only [motion,locV,flow3,pos,rate,if_neg (show n ≠ 5 by omega)]

theorem mag5_low : Agree 4 (mag5 p z e g) (Four.magnetic p z (locF p z) (locV p z)) :=
  magnetic_four p z (pos_low p z e) (motion_low p z e) _ _ _ _

theorem mag5_top (j : ℕ) (hj : j ≤ 5) :
    mag5 p z e g 5 j = fluxVec p z e g 5 j -
      cost (setup p z e g) (Four.magnetic p z (locF p z) (locV p z)) 5 j :=
  magnetic_five p z (pos_low p z e) (motion_low p z e) _ _ _ _ j hj

theorem point5 (hr : ∀ j, j ≤ 5 → rad5 p z e g j = 0)
    (hl : ∀ j, j ≤ 5 → lon5 p z e g j = 0)
    (hv : ∀ j, j ≤ 4 → vol5 p z e g j = 0) (hm : rot5 p z e g 1 = 0) :
    Step.Test 3 p (setup p z e g) (pos p z e) (motion p z e) (mag5 p z e g) := by
  obtain ⟨out,eq⟩ := magnetic_ok p (setup p z e g) (pos p z e) (motion p z e)
  exact ⟨fun _ => rfl,rfl,rfl,rfl,fun n _ => pos_out p z e n,fun n _ => motion_out p z e n,
    out,eq,fun j hj => sub_eq_zero.mp (hr j hj),fun j hj => sub_eq_zero.mp (hl j hj),
    fun j hj => sub_eq_zero.mp (hv j hj),sub_eq_zero.mp hm⟩

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
