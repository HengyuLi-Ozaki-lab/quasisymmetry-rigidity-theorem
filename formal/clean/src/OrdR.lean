import Ord

/-! # Scalar evaluation of the first obstruction

The linear position determines all lower tensor entries. In particular
the degree-two field at *zero* quadratic position must be kept in the
exterior derivative. At the end the only differentiated unknowns in the
mixed pivot are u₂, v₀, v₁. -/

noncomputable section
namespace QSR.Integration.Ord
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged

variable {ι : Type*}

section
variable {A B C : Type*} [AddCommMonoid C] (z : A → B → C) (u : Series A) (v : Series B)
private theorem c00 : conv z u v 0 0 =
    (z (u 0 0) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem c01 : conv z u v 0 1 =
    (z (u 0 0) (v 0 1) + z (u 0 1) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem c02 : conv z u v 0 2 =
    (z (u 0 0) (v 0 2) + z (u 0 1) (v 0 1) + z (u 0 2) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem c10 : conv z u v 1 0 =
    (z (u 0 0) (v 1 0)) +
    (z (u 1 0) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem c11 : conv z u v 1 1 =
    (z (u 0 0) (v 1 1) + z (u 0 1) (v 1 0)) +
    (z (u 1 0) (v 0 1) + z (u 1 1) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem c12 : conv z u v 1 2 =
    (z (u 0 0) (v 1 2) + z (u 0 1) (v 1 1) + z (u 0 2) (v 1 0)) +
    (z (u 1 0) (v 0 2) + z (u 1 1) (v 0 1) + z (u 1 2) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem c20 : conv z u v 2 0 =
    (z (u 0 0) (v 2 0)) +
    (z (u 1 0) (v 1 0)) +
    (z (u 2 0) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem c21 : conv z u v 2 1 =
    (z (u 0 0) (v 2 1) + z (u 0 1) (v 2 0)) +
    (z (u 1 0) (v 1 1) + z (u 1 1) (v 1 0)) +
    (z (u 2 0) (v 0 1) + z (u 2 1) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem c22 : conv z u v 2 2 =
    (z (u 0 0) (v 2 2) + z (u 0 1) (v 2 1) + z (u 0 2) (v 2 0)) +
    (z (u 1 0) (v 1 2) + z (u 1 1) (v 1 1) + z (u 1 2) (v 1 0)) +
    (z (u 2 0) (v 0 2) + z (u 2 1) (v 0 1) + z (u 2 2) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
end

def mixed (f : Frame ℝ ι) (p : Position ℝ ι 2) (s : ι) : ℝ :=
  f.k s * (f.D (p.v 0) s + f.τ s * p.u 1 s + 2*f.b*p.v 1 s) -
  dot (f.BY s) (p.t 1 s,p.u 1 s,p.v 0 s) +
  2 * (dot (f.BX s) (p.t 2 s,p.u 2 s,p.v 1 s) -
    (f.D (p.u 2) s + f.k s*p.t 2 s - f.τ s*p.v 1 s - f.a*p.u 1 s) / f.k s -
    f.k s * f.S s * (f.D (p.v 1) s + f.τ s*p.u 2 s - f.a*p.v 0 s))

def xPart (f : Frame ℝ ι) (p : Position ℝ ι 2) (s : ι) : ℝ :=
  2 * (f.k s * (f.τ s*p.u 0 s + f.b*p.v 0 s) -
    dot (f.BY s) (p.t 0 s,p.u 0 s,0)) +
  dot (f.BX s) (p.t 1 s,p.u 1 s,p.v 0 s) -
  (f.D (p.u 1) s + f.k s*p.t 1 s - f.τ s*p.v 0 s +
      2*f.b*p.u 2 s - 2*f.a*p.u 0 s)/f.k s -
  f.k s*f.S s*(f.D (p.v 0) s + f.τ s*p.u 1 s + 2*f.b*p.v 1 s)

theorem mixed_formula (f : Frame ℝ ι) (g : Lower ℝ ι 2)
    (p : Position ℝ ι 2) (s : ι) :
    curlRow f g {p with h := 0} 1 s = g.rot 1 s + mixed f p s := by
  norm_num [mixed, curlRow, binormal, normal, spin, vCoeff, pairing, atY, dot]
  ring!

theorem x_formula (f : Frame ℝ ι) (g : Lower ℝ ι 2)
    (p : Position ℝ ι 2) (z : ι → ℝ) (s : ι) :
    curlRow f g {p with h := z} 0 s = g.rot 0 s + xPart f p s +
      2 * f.k s * f.D z s + 2 * (f.a*f.k s*f.S s - (f.BY s).2.2) * z s := by
  norm_num [xPart, curlRow, binormal, normal, spin, vCoeff, pairing, atY, dot]
  ring!

def h0 (f : Frame ℝ ι) (g : Lower ℝ ι 2) (s : ι) :=
  (g.rot 1 s + mixed f (partialSolve f g) s) / (2*f.a*f.k s)

theorem h0_eq (f : Frame ℝ ι) (g : Lower ℝ ι 2) : (solve f g).h = h0 f g := by
  funext s
  have hm : curlRow f g (partialSolve f g) 1 s =
      g.rot 1 s + mixed f (partialSolve f g) s := mixed_formula f g (partialSolve f g) s
  simp only [solve,h0,hm]
  congr 1
  norm_num
  ring

theorem scalar_R (f : Frame ℝ ι) (g : Lower ℝ ι 2) (s : ι) :
    curlRow f g (solve f g) 0 s = g.rot 0 s + xPart f (partialSolve f g) s +
      2*f.k s*f.D (h0 f g) s + 2*(f.a*f.k s*f.S s - (f.BY s).2.2)*h0 f g s := by
  rw [← h0_eq]
  exact x_formula f g (partialSolve f g) (solve f g).h s

/-- The lower magnetic field used here is obtained by the A2 division,
including the coefficient of degree two. -/
def baseB (c : Params ℝ ι) (s : ι) :=
  divided c 2 (pos c (emptyPos 2) (emptyPos 3)) s

private lemma with_linear (c : Params ℝ ι) (s : ι) (B : Series (Vec ℝ)) :
    let p := restrict 2 (pos c (emptyPos 2) (emptyPos 3) s)
    let rot := conv dot (dX B) (dY p) - conv dot (dY B) (dX p)
    rot 1 0 = 2*dot (B 2 0) (eY (frame c) s) - dot (B 2 1) (eX (frame c) s) ∧
    rot 1 1 = dot (B 2 1) (eY (frame c) s) - 2*dot (B 2 2) (eX (frame c) s) := by
  norm_num [conv, Finset.sum_range_succ, dX,dY,scale,restrict,pos,dot,eY,eX,
    show (frame c).k=c.k from rfl,show (frame c).S=c.S from rfl]
  constructor <;> ring

theorem base_rot (c : Params ℝ ι) (s : ι) :
    let f := frame c
    let g := (completeLayers c).two
    let B := baseB c s
    g.rot 0 s = 2*dot (B 2 0) (eY f s) - dot (B 2 1) (eX f s) - c.K₀ ∧
    g.rot 1 s = dot (B 2 1) (eY f s) - 2*dot (B 2 2) (eX f s) := by
  have tar : curlTarget c 1 0 = c.K₀ ∧ curlTarget c 1 1 = 0 := by
    norm_num [curlTarget,c00,c01,c02,c10,c11,c12,c20,c21,c22,current,density,form,term,ψ,c₁]
    ring
  obtain ⟨h1,h2⟩ := with_linear c s (baseB c s)
  exact ⟨congrArg₂ (· - ·) h1 tar.1,(congrArg₂ (· - ·) h2 tar.2).trans (sub_zero _)⟩

open private pw pw_zero from Division

private lemma inverse01 (c : Params ℝ ι) (n i : ℕ) (h : n ≤ 1) :
    invM4 c n i = if i = 0 then 1 else 0 := by
  change ((term 0 0 (1:ℝ) + pw c 0 + pw c 1 + pw c 2 + pw c 3) n i) = _
  simp only [Pi.add_apply, pw_zero 3 (by omega : n ≤ 3),
    pw_zero 2 (by omega : n ≤ 2), pw_zero 1 h, add_zero]
  interval_cases n <;> simp [pw,term,density,form]

/-- When the zeroth field is axial, the transverse part of the
degree-two quotient receives both numerator degrees one and two. -/
private lemma div2 (c : Params ℝ ι) (V : Series (Vec ℝ)) (j : ℕ)
    (h : ∀ i, (V 0 i).2 = 0) :
    (conv scale (invM4 c) V 2 j).2 = (V 2 j).2 + (V 1 j).2 := by
  have act (m : ℕ) (hm : m ≤ 1) :
      (∑ i ∈ Finset.range (j+1), scale (invM4 c m i) (V (2-m) (j-i))) = V (2-m) j := by
    rw [Finset.sum_eq_single 0]
    · simp [inverse01 c m _ hm, scale]
    · intro b _ hb
      simp [inverse01 c m _ hm, scale,hb]
    · simp
  have last :
      (∑ i ∈ Finset.range (j+1), scale (invM4 c 2 i) (V 0 (j-i))).2 = 0 := by
    induction j with
    | zero => simp [scale,h]
    | succ j _ =>
      have aux (n : ℕ) :
          (∑ i ∈ Finset.range n, scale (invM4 c 2 i) (V 0 (j+1-i))).2 = 0 := by
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, Prod.snd_add, ih]; simp [scale,h]
      exact aux _
  unfold conv
  simp only [Finset.sum_range_succ (n:=2), Finset.sum_range_succ (n:=1),
    Finset.sum_range_one]
  rw [act 0 (by decide),act 1 (by decide)]
  simp [last]

private lemma transverse2 (c : Params ℝ ι) (s : ι) (j : ℕ) (hj : j ≤ 2) :
    let V := numerator c 2 (pos c (emptyPos 2) (emptyPos 3)) s
    (baseB c s 2 j).2 = (V 2 j).2 + (V 1 j).2 := by
  dsimp only [baseB,divided,restrict]
  rw [if_pos (by omega)]
  apply div2
  intro i
  unfold numerator
  simp only [Pi.add_apply,conv, Nat.zero_add, Nat.sub_zero, Finset.sum_range_one]
  have aux (n : ℕ) :
      (∑ l ∈ Finset.range n, scale (current c 0 l)
        (restrict 2 (arc c (pos c (emptyPos 2) (emptyPos 3)) s) 0 (i-l))).2 = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Prod.snd_add,ih]
      simp [scale,restrict,arc]
      split_ifs <;> simp
  rw [Prod.snd_add,aux]
  simp [jterm,restrict,pos,scale]

def rx (c : Params ℝ ι) (s : ι) :=
  2 * c.k s * (2 * (c.D (fun z => c.k z * c.S z) s + c.τ s/c.k s) + c.b*c.k s) -
  (-2*c.τ s*c.k s - c.a/c.k s)/c.k s -
  c.k s*c.S s*(2*c.D c.k s - c.a*c.k s*c.S s) - c.K₀

def ry (c : Params ℝ ι) (s : ι) :=
  c.k s * (2*c.D c.k s - c.a*c.k s*c.S s)

set_option maxHeartbeats 800000 in
theorem scalar_rot (c : Params ℝ ι) (s : ι) (hz : c.D 0 s = 0) :
    (completeLayers c).two.rot 0 s = rx c s ∧ (completeLayers c).two.rot 1 s = ry c s := by
  have t0 := transverse2 c s 0 (by decide)
  have t1 := transverse2 c s 1 (by decide)
  have t2 := transverse2 c s 2 (by decide)
  obtain ⟨ex,ey⟩ := base_rot c s
  rw [ex,ey]
  have hz' : c.D (fun _ => 0) s = 0 := hz
  simp only [dot,eY,eX,t0,t1,t2,show (frame c).k=c.k from rfl,
    show (frame c).S=c.S from rfl,mul_zero,zero_add,add_zero]
  norm_num [rx,ry,numerator,c00,c01,c02,c10,c11,c12,c20,c21,c22,current,
    density,form,term,ψ,jterm,arc,pos,restrict,scale,hz',hz]
  constructor <;> ring!

def missingH (c : Params ℝ ι) (s : ι) :=
  (ry c s + mixed (frame c) (partialSolve (frame c) (completeLayers c).two) s) /
    (2*c.a*c.k s)

def evalR (c : Params ℝ ι) (s : ι) :=
  rx c s + xPart (frame c) (partialSolve (frame c) (completeLayers c).two) s +
    2*c.k s*c.D (missingH c) s +
    2*(2*c.a*c.k s*c.S s - c.D c.k s)*missingH c s

theorem scalar_eval (c : Params ℝ ι) (s : ι) (hz : ∀ s, c.D 0 s = 0) (hk : c.k s ≠ 0) :
    curlRow (frame c) (completeLayers c).two (jet2 (frame c) (completeLayers c)) 0 s =
    evalR c s := by
  have hh : h0 (frame c) (completeLayers c).two = missingH c := by
    funext y
    rw [h0, (scalar_rot c y (hz y)).2]
    rfl
  have byc := (magnetic_columns c s hk (hz s)).2
  rw [jet2,scalar_R,hh,(scalar_rot c s (hz s)).1,byc]
  simp only [evalR,show (frame c).k=c.k from rfl,show (frame c).a=c.a from rfl,
    show (frame c).S=c.S from rfl,show (frame c).D=c.D from rfl]
  ring

def U (c : Params ℝ ι) (s : ι) := c.D (fun t => 1 / c.k t) s - c.τ s*c.k s*c.S s
def Vx (c : Params ℝ ι) (s : ι) := c.D (fun t => c.k t*c.S t) s + c.τ s/c.k s
def W (c : Params ℝ ι) (s : ι) := -c.τ s * c.k s
def Z (c : Params ℝ ι) (s : ι) := c.D c.k s

def radBase (c : Params ℝ ι) (s : ι) (i : Fin 3) : ℝ :=
  let k := c.k s
  let r := k*c.S s
  let v := Vx c s + c.b*k
  let w := W c s - c.a/k
  let z := Z c s - c.a*r
  if i = 0 then U c s/k + v*r
  else if i = 1 then v*k + w/k + z*r
  else z*k

def lngBase (c : Params ℝ ι) (s : ι) (i : Fin 3) : ℝ :=
  let k := c.k s
  let v := Vx c s + c.b*k
  let w := W c s - c.a/k
  let z := Z c s - c.a*k*c.S s
  c.p₂ i + if i = 0 then -1 + U c s^2 + v*Vx c s
  else if i = 1 then U c s * W c s + v*Z c s + w*U c s + z*Vx c s
  else w*W c s + z*Z c s

set_option maxHeartbeats 700000 in
theorem scalar_rad (c : Params ℝ ι) (s : ι) (hz : c.D 0 s = 0) (i : Fin 3) :
    (completeLayers c).two.rad i s = radBase c s i := by
  have hz' : c.D (fun _ => 0) s = 0 := hz
  fin_cases i <;>
    norm_num [completeLayers,completeLower,lower,radBase,U,Vx,W,Z,
      c00,c01,c02,c10,c11,c12,c20,c21,c22,dot,radial,radialTarget,numerator,
      current,density,term,form,ψ,restrict,arc,pos,jterm,scale,hz,hz'] <;> ring_nf!
  simp

set_option maxHeartbeats 900000 in
theorem scalar_lng (c : Params ℝ ι) (s : ι) (hz : c.D 0 s = 0)
    (hk : c.k s ≠ 0) (i : Fin 3) :
    (completeLayers c).two.lng i s = lngBase c s i := by
  have hz' : c.D (fun _ => 0) s = 0 := hz
  fin_cases i <;>
    norm_num [completeLayers,completeLower,lower,lngBase,U,Vx,W,Z,
      c00,c01,c02,c10,c11,c12,c20,c21,c22,dot,strengthPair,numerator,
      current,density,term,form,ψ,restrict,arc,pos,jterm,scale,hz,hz',hk] <;> ring!

set_option maxHeartbeats 550000 in
theorem scalar_vol (c : Params ℝ ι) (s : ι) (hk : c.k s ≠ 0) (hz : c.D 0 s = 0) (i : Fin 2) :
    (completeLayers c).two.vol i s = 0 := by
  fin_cases i <;>
    norm_num [completeLayers,completeLower,lower,dot,cross,dX,dY,
      c00,c01,c02,c10,c11,c12,c20,c21,c22,
      density,term,form,restrict,arc,pos,scale,hk] <;> exact hz

def scalarLower (c : Params ℝ ι) : Lower ℝ ι 2 :=
  ⟨fun i s => radBase c s i,fun i s => lngBase c s i,0,
    fun i s => if i = 0 then rx c s else ry c s⟩

def scalarFrame (c : Params ℝ ι) : Frame ℝ ι :=
  ⟨c.k,c.S,c.τ,c.a,c.b,c.D,
    fun s => (1,U c s,Vx c s + c.b*c.k s),
    fun s => (0,W c s - c.a/c.k s,Z c s - c.a*(c.k s*c.S s))⟩

private theorem lower_ext (x y : Lower ℝ ι 2) (h1 : x.rad = y.rad)
    (h2 : x.lng = y.lng) (h3 : x.vol = y.vol) (h4 : x.rot = y.rot) : x = y := by
  cases x
  cases y
  simp_all

theorem remove_convolutions (c : Params ℝ ι) (hz : ∀ s, c.D 0 s = 0)
    (hk : ∀ s, c.k s ≠ 0) :
    (completeLayers c).two = scalarLower c ∧ frame c = scalarFrame c := by
  constructor
  · apply lower_ext
    · exact funext fun i => funext fun s => scalar_rad c s (hz s) i
    · exact funext fun i => funext fun s => scalar_lng c s (hz s) (hk s) i
    · exact funext fun i => funext fun s => scalar_vol c s (hk s) (hz s) i
    · funext i s
      fin_cases i
      · exact (scalar_rot c s (hz s)).1
      · exact (scalar_rot c s (hz s)).2
  · have hx : (frame c).BX = (scalarFrame c).BX := by
      funext s
      rw [(magnetic_columns c s (hk s) (hz s)).1]
      simp [scalarFrame,U,Vx,mul_assoc]
    have hy : (frame c).BY = (scalarFrame c).BY :=
      funext fun s => (magnetic_columns c s (hk s) (hz s)).2
    change Frame.mk c.k c.S c.τ c.a c.b c.D (frame c).BX (frame c).BY = _
    rw [hx,hy]
    rfl

/-- The homogeneous obstruction with no series convolution or division
remaining. Only ordinary scalar operations and differentiation occur. -/
def scalarExpression (c : Params ℝ ι) (s : ι) :=
  let f := scalarFrame c
  let g := scalarLower c
  let p := partialSolve f g
  let h := fun z => (ry c z + mixed f p z) / (2*c.a*c.k z)
  rx c s + xPart f p s + 2*c.k s*c.D h s +
    2*(2*c.a*c.k s*c.S s - c.D c.k s)*h s

theorem unpack_R (c : Params ℝ ι) (hz : ∀ s, c.D 0 s = 0)
    (hk : ∀ s, c.k s ≠ 0) (s : ι) :
    curlRow (frame c) (completeLayers c).two (jet2 (frame c) (completeLayers c)) 0 s =
      scalarExpression c s := by
  obtain ⟨eg,ef⟩ := remove_convolutions c hz hk
  rw [scalar_eval c s hz (hk s),evalR]
  unfold missingH
  rw [eg,ef]
  rfl

theorem actual_R {Ω : Set V} {B : Target.Field} {Ψ : Scalar} (m : Mark Ω B Ψ)
    (r : Remaining) (s : m.interval) :
    R m r s.val = scalarExpression (m.params r) s := by
  have hz : ∀ y, (m.params r).D 0 y = 0 := fun y => by
    change m.D 0 y = 0
    simpa using m.D_restrict (fun _ => (0:ℝ)) y
  rw [R]
  rw [dif_pos s.property]
  exact unpack_R (m.params r) hz (fun y => (m.k_pos r y).ne') s

end QSR.Integration.Ord
