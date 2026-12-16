import HeightGq
noncomputable section
namespace QSR.Integration.LiveSx.Rings
open QSR.Target QSR.LocalJet Ord.AxisField.Lower.PackT
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {C : ℝ} (g : Rings m r C)

structure Spot where
  hi : ℤ
  lo : ℤ
  poly : Data

namespace Spot
noncomputable def add (p q : Spot) : Spot :=
  ⟨max p.hi q.hi,max p.lo q.lo,p.poly.plus q.poly⟩
noncomputable def mul (p q : Spot) : Spot :=
  ⟨p.hi+q.hi,max (p.lo+q.hi) (p.hi+q.lo),p.poly.mul q.poly⟩
noncomputable def neg (p : Spot) : Spot := ⟨p.hi,p.lo,p.poly.neg⟩
noncomputable def hide : Spot := ⟨0,0,.bad⟩
noncomputable def lit (n : ℕ) : Spot := ⟨if n=0 then -100 else 0,-100,.lit n⟩
noncomputable def invN (n : ℕ) : Spot := ⟨0,-100,(Data.lit n).inverse⟩
end Spot

def Tracks (g : Rings m r C) (σ : ℕ → ℝ) (x : m.interval → ℝ) (p : Spot) : Prop :=
  p.poly.ok=true → ∃ y, Fits m r C σ y p.poly ∧ g.Bound p.hi y ∧ g.Bound p.hi x ∧
    g.Bound p.lo (x-y)

variable {σ : ℕ → ℝ} {x x' : m.interval → ℝ} {p q : Spot}

theorem Tracks.hide : g.Tracks σ x .hide := by intro h; contradiction

theorem Tracks.exact {f : Data} (h : Fits m r C σ x f)
    {d : ℤ} (hx : g.Bound d x) (e : ℤ) : g.Tracks σ x ⟨d,e,f⟩ :=
  fun _ => ⟨x,h,hx,hx,by rw [sub_self];exact Bound.zero _ _⟩

theorem Tracks.lit (n : ℕ) : g.Tracks σ (fun _ => (n:ℝ)) (.lit n) := by
  apply Tracks.exact _ (fun s => Correct.lit _ n)
  split
  · next e => subst n;simpa only [Nat.cast_zero] using Bound.zero g (-100)
  exact Bound.const g _
theorem Tracks.invN (n : ℕ) : g.Tracks σ (fun _ => (n:ℝ)⁻¹) (.invN n) := by
  apply Tracks.exact _ _ (Bound.const g _)
  intro s
  exact (Correct.lit _ n).inverse (mul_ne_zero (m.k_pos r s).ne' m.a_ne)

variable {g}

theorem Tracks.add (a : g.Tracks σ x p) (b : g.Tracks σ x' q) :
    g.Tracks σ (x+x') (p.add q) := by
  intro hp
  have ok : (p.poly.plus q.poly).ok=true := hp
  simp only [Data.plus,Bool.and_eq_true] at ok
  obtain ⟨y,h,u,v,e⟩ := a ok.1.1
  obtain ⟨y',h',u',v',e'⟩ := b ok.1.2
  exact ⟨y+y',h.add h',u.add u',v.add v',by
    rw [show x+x'-(y+y')=x-y+(x'-y') by abel]
    exact e.add e'⟩

theorem Tracks.mul (a : g.Tracks σ x p) (b : g.Tracks σ x' q) :
    g.Tracks σ (x*x') (p.mul q) := by
  intro hp
  have ok : (p.poly.mul q.poly).ok=true := hp
  simp only [Data.mul,Bool.and_eq_true] at ok
  obtain ⟨y,h,u,v,e⟩ := a ok.1.1
  obtain ⟨y',h',u',v',e'⟩ := b ok.1.2
  exact ⟨y*y',h.mul h',u.mul u',v.mul v',by
    rw [show x*x'-y*y'=(x-y)*x'+y*(x'-y') by ring]
    exact (e.mul v').add (u.mul e')⟩

theorem Tracks.neg (a : g.Tracks σ x p) : g.Tracks σ (-x) p.neg := by
  intro hp
  have ok : p.poly.neg.ok=true := hp
  simp only [Data.neg,Bool.and_eq_true] at ok
  obtain ⟨y,h,u,v,e⟩ := a ok.1
  exact ⟨-y,h.neg,u.neg,v.neg,by rw [show -x - -y= -(x-y) by abel];exact e.neg⟩

theorem Tracks.small (a : g.Tracks σ x p) (hp : p.poly.ok=true)
    (zero : x=0) (hy : Fits m r C σ x' p.poly) : g.Bound p.lo x' := by
  obtain ⟨y,h,_,_,e⟩ := a hp
  rw [←hy.to_point hp,h.to_point hp]
  rw [zero,zero_sub] at e
  simpa only [neg_neg] using e.neg

end QSR.Integration.LiveSx.Rings
