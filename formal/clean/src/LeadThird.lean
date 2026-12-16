import LeadContract

/-! The third transverse curl equation split into its differentiated
part and a derivative-free part. All identities here hold for the actual
recursion, without a regularity assumption on the coefficients. -/
noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
variable {ι : Type*}

def endRow (f : Frame ℝ ι) (g : Lower ℝ ι 3) (p : Position ℝ ι 3) (s : ι) :=
  g.rot 2 s +
    (f.k s * (f.τ s * p.u 2 s + 3*f.b*p.v 2 s-2*f.a*p.v 0 s) -
      dot (f.BY s) (p.t 2 s,p.u 2 s,p.v 1 s)) +
    3 * (dot (f.BX s) (p.t 3 s,p.u 3 s,p.v 2 s) -
      (f.k s*p.t 3 s-f.τ s*p.v 2 s-f.a*p.u 2 s) / f.k s -
      f.k s*f.S s*(f.τ s*p.u 3 s-f.a*p.v 1 s))

theorem endRow_eq (f : Frame ℝ ι) (g : Lower ℝ ι 3) (p : Position ℝ ι 3) (s : ι) :
    curlRow f g p 2 s = endRow f g p s +
      (f.k s*f.D (p.v 1) s-3/f.k s*f.D (p.u 3) s-3*f.k s*f.S s*f.D (p.v 2) s) := by
  norm_num [endRow,curlRow,binormal,normal,spin,vCoeff,pairing,atY,dot]
  ring!

def left (f : Frame ℝ ι) (g : Lower ℝ ι 3) (p : Position ℝ ι 3) (i : Fin 4) (s : ι) :=
  (g.lng i s + spin f 3 (atY p.t) i.val s)/2

def algebraic (f : Frame ℝ ι) (g : Lower ℝ ι 3) (s : ι) :=
  let p := solve f g
  (-(f.k s)^2/2*g.vol 1 s+(f.k s)^2*f.S s*g.vol 2 s)+
    cov (f.k s) (f.S s) (left f g p 1 s) (left f g p 2 s) (left f g p 3 s)

def wp (f : Frame ℝ ι) (p : Position ℝ ι 3) (s : ι) :=
  f.k s*p.v 1 s-3/f.k s*p.u 3 s-3*f.k s*f.S s*p.v 2 s

theorem wp_eq (f : Frame ℝ ι) (g : Lower ℝ ι 3) (s : ι) (hk : f.k s ≠ 0) :
    let p := solve f g
    wp f p s = algebraic f g s +
      cov (f.k s) (f.S s) (f.D (p.t 1) s) (f.D (p.t 2) s) (f.D (p.t 3) s) := by
  norm_num [wp,algebraic,cov,left,solve,partialSolve,area,tangential]
  field_simp
  ring!

def dwCoeff (k j d e t1 t2 t3 : ℝ) :=
  -2*k*d*t1+(4*k*d*j+2*k^2*e)*t2+(6*d/k^3-6*k*d*j^2-6*k^2*j*e)*t3

def dwPos (k j d e v1 u3 v2 : ℝ) :=
  d*v1+3*d/k^2*u3-3*(d*j+k*e)*v2

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} (m : Mark Ω B Ψ) (r : Remaining)

def third := (completeLayers (m.params r)).three (qpos m r)
def tri := solve (frame (m.params r)) (third m r)
def wThird := wp (frame (m.params r)) (tri m r)
def gLower (s : m.interval) :=
  let p := tri m r
  let y := low m s.val
  algebraic (frame (m.params r)) (third m r) s -
    dwCoeff (k y) (j y) (d y) (e y) (p.t 1 s) (p.t 2 s) (p.t 3 s)
def yLower (s : m.interval) :=
  let p := tri m r
  let y := low m s.val
  endRow (frame (m.params r)) (third m r) p s -
    dwPos (k y) (j y) (d y) (e y) (p.v 1 s) (p.u 3 s) (p.v 2 s)

theorem projection_Y (s : m.interval) :
    let p := tri m r
    let y := low m s.val
    Y m r s.val = endRow (frame (m.params r)) (third m r) p s +
      (k y*m.D (p.v 1) s-3/k y*m.D (p.u 3) s-3*k y*j y*m.D (p.v 2) s) := by
  rw [Y]
  rw [dif_pos s.property]
  exact endRow_eq (frame (m.params r)) (third m r) (tri m r) s

theorem projection_w (s : m.interval) :
    let p := tri m r
    let y := low m s.val
    wThird m r s = algebraic (frame (m.params r)) (third m r) s +
      cov (k y) (j y) (m.D (p.t 1) s) (m.D (p.t 2) s) (m.D (p.t 3) s) :=
  wp_eq (frame (m.params r)) (third m r) s (m.k_pos r s).ne'

theorem projection_G (s : m.interval) :
    let p := tri m r
    let y := low m s.val
    G m r s = cov (k y) (j y) (p.t 1 s) (p.t 2 s) (p.t 3 s) := by
  rfl

end QSR.Integration.Ord.Lead
