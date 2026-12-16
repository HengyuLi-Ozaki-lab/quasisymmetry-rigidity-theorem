import FifthPosition
import FifthField

/-! Discard the four geometric functions already encoded in the conic.
No slot restrictions are imposed on the unknown fifth current. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.FiveJet
open Four QSR.Target QSR.LocalJet QSR.Projection.Gauged

def Extra.mass4 (e : Extra) : Fin 5 → ℝ := ![e.k40,e.k31,e.k22,e.k13,e.k04]
def Extra.current5 (e : Extra) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => e.g50
  | 1 => e.g41
  | 2 => e.g32
  | 3 => e.g23
  | 4 => e.g14
  | 5 => e.g05
  | j+6 => g (j+6)

def setup (p : AtPoint) (z : High) (e : Extra) (g : ℕ → ℝ) : Step.Data :=
  let w := prescribed p.c p.M p.t z
  Step.chart5 w e.mass4 (e.current5 g) e.n3 (Step.desired5 w e.mass4)

theorem setup_of_data (p : AtPoint) (w : Params ℝ ℝ)
    (d : Data3 p (small p.c p.M p.t (high w)) w) (l : Fin 5 → ℝ) (g : ℕ → ℝ) (a : ℝ) :
    Step.chart5 w l g a (Step.desired5 w l) =
      setup p (high w) (extra l g a) g := by
  let q := small p.c p.M p.t (high w)
  have hp : w.p₂ = ![q.p,0,p.c^2*(q.p-2)] := by
    funext i
    fin_cases i
    · exact d.p0
    · exact d.p1
    · exact d.p2
  have hm : w.m₂ = ![q.a,q.b,q.d] := by
    funext i
    fin_cases i
    · exact d.m0
    · exact d.m1
    · exact d.m2
  have hf : w.f₃ = ![q.A,q.B,q.C,q.D] := by
    funext i
    fin_cases i
    · exact d.f0
    · exact d.f1
    · exact d.f2
    · exact d.f3
  have hj : w.m₃ = ![w.m₃ 0,w.m₃ 1,w.m₃ 2,w.m₃ 3] := by
    funext i
    fin_cases i <;> rfl
  have h4 : w.f₄ = ![w.f₄ 0,w.f₄ 1,w.f₄ 2,w.f₄ 3,w.f₄ 4] := by
    funext i
    fin_cases i <;> rfl
  have eq : {w with k:=0, S:=0, τ:=0, D:=0} = prescribed p.c p.M p.t (high w) := by
    rw [d.a,d.b,d.lam,d.key,d.n2,hp,hm,hf,hj,h4]
    rfl
  have mass : (extra l g a).mass4 = l := by funext i; fin_cases i <;> rfl
  have flux : (extra l g a).current5 g = g := by
    funext j
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl
  unfold setup
  rw [← eq,mass,flux]
  rfl

theorem actual_setup {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    {h : Ready u m} {pin : Pivot.PinneyCase m} {r : Remaining}
    (n : Normal m r) (t : ThroughThree h pin r)
    (l : Fin 5 → ℝ) (g : ℕ → ℝ) (a s : ℝ) :
    Step.chart5 (normalized m r) l g a (Step.desired5 (normalized m r) l) =
      setup (atTime h pin s) (high (normalized m r)) (extra l g a) g := by
  have b := data3 h pin r n s
  rw [profile_eq t] at b
  exact setup_of_data (atTime h pin s) (normalized m r) b l g a

end QSR.Integration.Ord.Lead.Perm.Body.FiveJet
