import BodyCandidate
import BodyArcSmooth
import BodySource
import BodyQuad
import CubicProfile

/-! The same measured chart supplies the true normalized jet, its arclength
derivative and the scalar data in the two-row cubic test. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} {m : Mark Ω B Ψ}

def profile (m : Mark Ω B Ψ) (r : Remaining) : Cubic.Params :=
  let w := normalized m r
  ⟨p0hat m r,w.f₃ 0,w.f₃ 1,w.f₃ 2,w.f₃ 3,w.m₂ 0,w.m₂ 1,w.m₂ 2,w.n₂⟩

def second (q c M t X Y : ℝ) : ℕ → Triple
  | 0 => quad₀ q c M t X Y
  | 1 => quad₁ q c M t X Y
  | 2 => quad₂ q c M t X Y
  | _ => 0

def calibrated (m : Mark Ω B Ψ) (r : Remaining) (s : ℝ) :=
  second (p0hat m r) (Pivot.c m) (Pivot.M m) (Pivot.t₀ m) (Pivot.X m s) (Pivot.Y m s)

structure Measured (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining)
    (l : Fin 5 → ℝ) (F V G : ℝ → Jets) : Prop where
  origin : ∀ s j, F s 0 j = 0
  left : ∀ s, F s 1 0 = eU
  right : ∀ s, F s 1 1 = eV
  base : ∀ s, V s 0 0 = eT
  pos : ∀ s n j, n < j → F s n j = 0
  velout : ∀ s n j, n < j → V s n j = 0
  diff : ∀ s n, 1 ≤ n → n ≤ 4 → ∀ j, DifferentiableAt ℝ (fun t => F t n j) s
  vel : ∀ s n, 1 ≤ n → n ≤ 4 → ∀ j, V s n j =
    (atTime h pin s).conn (F s n j) (deriv (fun t => F t n j) s)
  quadratic : ∀ s j, F s 2 j = calibrated m r s j
  laws : ∀ s, Laws (atTime h pin s) (normalized m r) l (F s) (V s) (G s)

theorem Measured.trial {h : Ready u m} {pin : Pivot.PinneyCase m} {r : Remaining}
    {l : Fin 5 → ℝ} {F V G : ℝ → Jets} (a : Measured h pin r l F V G) :
    Trial (atTime h pin) (normalized m r) l F V G := by
  refine ⟨?_,fun s n lo hi => a.diff s n lo (by omega),fun s n lo hi => a.vel s n lo (by omega)⟩
  intro s
  have b := a.laws s
  exact ⟨a.origin s,a.left s,a.right s,a.base s,fun n _ => a.pos s n,fun n _ => a.velout s n,
    fun n hn => b.support n (by omega),fun n hn j _ => b.field n (by omega) j,
    b.radialEq 3 (by decide) (by decide),b.pairEq 3 (by decide) (by decide),
    b.volumeEq 2 (by decide) (by decide),b.curlEq 2 (by decide) (by decide) 1 (by decide)⟩

variable (h : Ready u m) (pin : Pivot.PinneyCase m)
variable (r : Remaining) (y : QSR.Projection.Position ℝ m.interval 3)
  (z : QSR.Projection.Position ℝ m.interval 4)

def marked := immersion (m.params r) (qpos m r) y z

def place (s : ℝ) : Jets :=
  (atTime h pin s).lower (Pivot.f m) (marked r y z (idx h s))

def speed (s : ℝ) : Jets :=
  (atTime h pin s).lower 1 (arc (m.params r) (marked r y z) (idx h s))

theorem out (s : m.interval) (n j : ℕ) (hj : n < j) :
    marked r y z s n j = 0 := by
  match n with
  | 0 => rfl
  | 1 =>
    obtain ⟨i,rfl⟩ : ∃ i, j = i+2 := ⟨j-2,by omega⟩
    rfl
  | 2 => exact posVec_out _ _ _ hj
  | 3 => exact posVec_out _ _ _ hj
  | 4 => exact posVec_out _ _ _ hj
  | _+5 => rfl

theorem place_out (s : ℝ) (n j : ℕ) (hj : n < j) :
    place h pin r y z s n j = 0 := by
  rw [place,AtPoint.lower,out _ _ _ _ n j hj]
  simp [AtPoint.back,scale]

theorem speed_out (s : ℝ) (n j : ℕ) (hj : n < j) :
    speed h pin r y z s n j = 0 := by
  have zD : (m.params r).D 0 (idx h s) = 0 := by
    change m.D 0 _ = 0
    simpa using m.D_restrict (fun _ => (0:ℝ)) (idx h s)
  rw [speed,AtPoint.lower]
  have zero : arc (m.params r) (marked r y z) (idx h s) n j = 0 := by
    by_cases hn : n = 0
    · simp [arc,hn,Nat.ne_of_gt ((Nat.zero_le _).trans_lt hj)]
    · simp only [arc,if_neg hn,out r y z _ n j hj]
      change ((m.params r).D 0 _ - _ * 0, (m.params r).D 0 _ + _ * 0 - _ * 0,
        (m.params r).D 0 _ + _ * 0) = _
      simp [zD]
  rw [zero]
  simp [AtPoint.back,scale]

theorem place_base (s : ℝ) (j : ℕ) : place h pin r y z s 0 j = 0 := by
  rw [place,AtPoint.lower,show marked r y z (idx h s) 0 j = 0 from rfl]
  simp [AtPoint.back,scale]

theorem speed_base (s : ℝ) : speed h pin r y z s 0 0 = eT := by
  simp [speed,AtPoint.lower,arc,AtPoint.back,scale,eT]

theorem place_x (s : ℝ) : place h pin r y z s 1 0 = eU := by
  let a := atTime h pin s
  have k := (arc_frame h pin r s).1
  have S : (m.params r).S (idx h s) = a.σ * (-a.y/(a.c*a.x^2))/a.f^2 := by
    have sh := pin.shear s
    have xu : a.x^2 = Pivot.X m s := by simp only [a,atTime,div_pow,Pivot.X,Pivot.U]
    rw [xu]
    have t : a.f^2*(m.params r).S (idx h s)/a.σ = -a.y/(a.c*Pivot.X m s) := sh
    rw [← t]
    have hs := a.sig_ne
    have hf := a.hf.ne'
    field_simp
  have hf := a.hf.ne'
  have hx := a.hx.ne'
  have hc := a.hc.ne'
  have ke : (m.params r).k (idx h s) = a.f*a.x := k
  change scale (a.f/a.ρ^0) (a.back (0,1/(m.params r).k (idx h s),
    (m.params r).k (idx h s)*(m.params r).S (idx h s))) = eU
  rw [ke,S]
  simp only [scale,AtPoint.back,eU,Prod.mk.injEq,pow_zero,div_one,mul_zero,true_and]
  constructor
  · field_simp
  · field_simp
    linear_combination -a.f^3 * a.x^2 * a.y * a.c * a.hs

theorem place_y (s : ℝ) : place h pin r y z s 1 1 = eV := by
  let a := atTime h pin s
  have ke : (m.params r).k (idx h s) = a.f*a.x := (arc_frame h pin r s).1
  change scale (a.f/a.ρ^1) (a.back (0,0,(m.params r).k (idx h s))) = eV
  have hf := a.hf.ne'
  have hx := a.hx.ne'
  have hs := a.sig_ne
  simp only [ke,scale,AtPoint.back,eV,Prod.mk.injEq,pow_one,AtPoint.ρ,mul_zero,
    zero_div,add_zero,true_and]
  field_simp; ring

theorem place_two (e : Entry m r) (s : ℝ) (j : ℕ) :
    place h pin r y z s 2 j = calibrated m r s j := by
  match j with
  | 0 => exact quad0 h pin r e s
  | 1 => exact quad1 h pin r e s
  | 2 => exact quad2 h pin r e s
  | j+3 => exact place_out h pin r y z s 2 _ (by omega)

end QSR.Integration.Ord.Lead.Perm.Body
