import BaseUb
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SlowUb
open QSR.Target QSR.LocalJet Third Labels0au.NormalizeHb CommonTP SlowUa Taylor0av
set_option maxHeartbeats 60000000
set_option maxRecDepth 130000
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {r : Remaining}
variable {H J L X D M N F₂ A₀ A₂ R : ℝ}

theorem labels0 (s : Static0z.Static m r) (k : CommonTK.Labels m r)
    (x : Bound0y.tag m r=52/9) (p : CommonTD.H2 m r= -320/27)
    {t : ℝ} (g : GF0 m r t) :
    CommonTT.Labels (consts m r) X0 (m.b*r.K₀) L0
      (D0 (m.b*r.K₀) (m.b*t)) (M0 (m.b*t)) (N0 (m.b*r.K₀) (m.b*t)) := by
  obtain ⟨e,r⟩ := FastTf.slow k s
  have l : m.b*m.lam=L0 := by
    rw [p,x] at r
    unfold L0
    linear_combination -r/8
  have a := pre s e (X:=X0) x l
  have h := ofGF0 (RingHom.id ℝ) g
  obtain ⟨u,v,w⟩ := project0 h a.r l a.m0
  exact normalize a u v w

theorem labels1 (s : Static0z.Static m r) (k : CommonTK.Labels m r)
    (x : Bound0y.tag m r= -7796/583) (p : CommonTD.H2 m r= -3842240/339889)
    {t : ℝ} (g : GF1 m r t) :
    CommonTT.Labels (consts m r) X1 (m.b*r.K₀) L1
      (D1 (m.b*r.K₀) (m.b*t)) (M1 (m.b*t)) (N1 (m.b*r.K₀) (m.b*t)) := by
  obtain ⟨e,r⟩ := FastTf.slow k s
  have l : m.b*m.lam=L1 := by
    rw [p,x] at r
    unfold L1
    linear_combination -r/8
  have a := pre s e (X:=X1) x l
  have h := ofGF1 (RingHom.id ℝ) g
  obtain ⟨u,v,w⟩ := project1 h a.r l a.m0
  exact normalize a u v w

end QSR.Integration.Ord.AxisField.Lower.SlowUb
