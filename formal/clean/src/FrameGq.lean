import EulerGq
import RelationGq
import SpotGq
noncomputable section
namespace QSR.Integration.LiveSx.Rings
open QSR.Target QSR.LocalJet Ord.AxisField.Lower.PackT
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {C : ℝ} (g : Rings m r C)

structure Frame where
  hi : ℤ
  lo : ℤ
  base : Data
  tilt : Data

namespace Frame
noncomputable def valid (q : Frame) : Bool :=
  decide (q.lo≤q.hi) && (checked q.base q.hi && linear q.base) &&
    (checked q.tilt q.hi && linear q.tilt)
noncomputable def top (q : Frame) : Spot :=
  ⟨q.hi,q.lo,q.base.plus (q.tilt.mul (.atom 1))⟩
noncomputable def rate (q : Frame) : Spot :=
  ⟨q.hi,q.lo,((radial q.base).mul (.atom 1)).plus
    ((((radial q.tilt).mul (.atom 1)).mul (.atom 1)).plus (q.tilt.mul wMove))⟩
noncomputable def residual (q : Frame) (p : Spot) (r : Data) : Data :=
  (p.poly.plus q.top.poly.neg).plus (r.mul conic).neg
noncomputable def check (q : Frame) (p : Spot) (r : Data) :=
  (p.poly.ok && (decide (p.lo≤q.lo) && q.valid)) &&
    (verify r && ((q.residual p r).ok && below (q.residual p r) q.lo))
noncomputable def read (q : Frame) (m : Mark Ω B Ψ) (r : Remaining) (C : ℝ) (σ : ℕ → ℝ) :=
  point m r C σ q.base + point m r C σ q.tilt * w m r

end Frame
variable {σ : ℕ → ℝ} {q : Frame} {x : m.interval → ℝ} {p : Spot}
def Hold (g : Rings m r C) (σ : ℕ → ℝ) (x : m.interval → ℝ) (q : Frame) : Prop :=
  q.valid=true ∧ g.Bound q.lo (x-q.read m r C σ)

theorem Frame.checked {q : Frame} (e : q.valid=true) :
    q.lo≤q.hi ∧ (verify q.base=true ∧ below q.base q.hi=true ∧ linear q.base=true) ∧
      verify q.tilt=true ∧ below q.tilt q.hi=true ∧ linear q.tilt=true := by
  simp only [Frame.valid,Rings.checked,Bool.and_eq_true,decide_eq_true_eq] at e
  exact ⟨e.1.1,⟨e.1.2.1.1,e.1.2.1.2,e.1.2.2⟩,e.2.1.1,e.2.1.2,e.2.2⟩

theorem Frame.fits {q : Frame} (e : q.valid=true) :
    Fits m r C σ (q.read m r C σ) q.top.poly :=
  (Fits.from_verify (Frame.checked e).2.1.1).add ((Fits.from_verify (Frame.checked e).2.2.1).mul fits_w)

include g
theorem frame_bound (e : q.valid=true) :
    g.Bound q.hi (q.read m r C σ) := by
  obtain ⟨_,⟨_,la,_⟩,_,lb,_⟩ := Frame.checked e
  apply (g.point_bound la).plus
  have h := (g.point_bound (σ:=σ) lb).mul (g.small g.wR)
  rwa [add_zero] at h

theorem frame_rate (e : q.valid=true) :
    Fits m r C σ ((m.params r).D (q.read m r C σ)) q.rate.poly := by
  obtain ⟨_,⟨v,la,a⟩,u,lb,b⟩ := Frame.checked e
  have hx := (g.point_bound (σ:=σ) la).mem
  have hy := (g.point_bound (σ:=σ) lb).mem
  have hw : w m r ∈ g.A := g.sub g.wR
  rw [Frame.read,g.add hx (g.A.mul_mem hy hw),g.mul hy hw]
  exact (Fits.axial g (Fits.from_verify v) a hx).add
    (((Fits.axial g (Fits.from_verify u) b hy).mul fits_w).add
      ((Fits.from_verify u).mul (g.fits_move)))

variable {g}

theorem Hold.bound (h : g.Hold σ x q) : g.Bound q.hi x := by
  have eq := (h.2.up (Frame.checked h.1).1).plus (g.frame_bound (σ:=σ) h.1)
  rwa [sub_add_cancel] at eq

theorem Hold.top (h : g.Hold σ x q) : g.Tracks σ x q.top :=
  fun _ => ⟨_,Frame.fits h.1,g.frame_bound h.1,h.bound,h.2⟩

theorem Hold.rate (h : g.Hold σ x q) :
    g.Tracks σ ((m.params r).D x) q.rate := by
  have e := h.2.rate
  rw [g.sub_rate h.bound.mem (g.frame_bound (σ:=σ) h.1).mem] at e
  exact fun _ => ⟨_,g.frame_rate h.1,(g.frame_bound (σ:=σ) h.1).rate,h.bound.rate,e⟩

theorem Hold.of_check (sb : σ 4=m.b) {d : Data}
    (h : g.Tracks σ x p) (hc : q.check p d=true) : g.Hold σ x q := by
  simp only [Frame.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨op,e,v⟩,vd,oe,bd⟩ := hc
  obtain ⟨y,f,_,_,hy⟩ := h op
  have hh := f.sub (Frame.fits v)
  have hz := (Fits.from_verify (m:=m) (r:=r) (C:=C) (σ:=σ) vd).mul (g.fits_conic sb)
  rw [mul_zero] at hz
  have hi := hh.sub hz
  rw [sub_zero] at hi
  have hb := (hy.up e).plus (Fits.bound g hi oe bd)
  rw [sub_add_sub_cancel] at hb
  exact ⟨v,hb⟩

end QSR.Integration.LiveSx.Rings
