import FourData

/-! The solved cubic profile and the remaining parameters determine the
scalar series of the quartic step. Curvature, shear, torsion and the
derivative operator of the old parameter record are not read by chart. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Four
open QSR.Projection.Gauged QSR.Target QSR.LocalJet

def prescribed (c M t : ℝ) (z : High) : Params ℝ ℝ :=
  let q := small c M t z
  ⟨0,0,0,0,-c,-1/c,2*t,keyValue c M t q.p,z.h2,q.n,
    ![q.p,0,c^2*(q.p-2)], ![q.a,q.b,q.d], ![q.A,q.B,q.C,q.D],
    ![z.j30,z.j21,z.j12,z.j03], ![z.f40,z.f31,z.f22,z.f13,z.f04]⟩

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {h : Ready u m} {pin : Pivot.PinneyCase m} {r : Remaining}

theorem profile_eq (a : ThroughThree h pin r) :
    profile m r = small (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (high (normalized m r)) := by
  obtain ⟨hp,hd,hA,hC,ha,hn⟩ := a.2.1
  let q := profile m r
  change Cubic.Params.mk q.p q.A q.B q.C q.D q.a q.b q.d q.n = _
  dsimp only [q]
  rw [hp,hA,hC,hd,ha,hn]
  rfl

theorem chart_of_data (p : AtPoint) (w : Params ℝ ℝ)
    (d : Data3 p (small p.c p.M p.t (high w)) w) (l : Fin 5 → ℝ) :
    Step.chart w l = Step.chart (prescribed p.c p.M p.t (high w)) l := by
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
  rw [← eq]
  rfl

theorem chart_eq (e : Normal m r) (a : ThroughThree h pin r) :
    Step.chart (normalized m r) 0 =
      Step.chart (prescribed (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (high (normalized m r))) 0 := by
  have d := data3 h pin r e 0
  rw [profile_eq a] at d
  exact chart_of_data (atTime h pin 0) (normalized m r) d 0

theorem curl_eq (e : Normal m r) (a : ThroughThree h pin r) :
    curlTarget (normalized m r) =
      curlTarget (prescribed (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (high (normalized m r))) :=
  congrArg Step.Data.rot (chart_eq e a)

end QSR.Integration.Ord.Lead.Perm.Body.Four
