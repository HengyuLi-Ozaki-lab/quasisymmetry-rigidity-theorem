import Affine46
import Head46
import Reality46

/-! A single affine slope for the angular speed is incompatible with
the two real, interchanged faces at a radial pole. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F}
    {k j : F} (f : Fiber d k j)
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1450000

def AffineTurn : Prop :=
  ∃ a b : F, a ∈ layer d k j 1 ∧ b ∈ layer d k j 1 ∧ f.m = a + b*f.s

theorem W.to_linear {f : Fiber d k j} {y : F} (hy : f.W 1 y) (am : f.AffineTurn) :
    ∃ a b : F, a ∈ layer d k j 1 ∧ b ∈ layer d k j 1 ∧ y = a + b*f.s := by
  obtain ⟨a,b,x,z,e⟩ := am
  obtain ⟨u,v,w,i,l,p,g⟩ := hy.affine
  refine ⟨u+w*a,v+w*b,add_mem i (mul_mem p x),add_mem l (mul_mem p z),?_⟩
  rw [g,e]
  ring

theorem no_radial_square (tr : Transcendental (layer d k j 1) f.s) (am : f.AffineTurn)
    (sq : f.W 1 (f.s^2)) : False := by
  obtain ⟨a,b,x,y,e⟩ := sq.to_linear am
  obtain ⟨O,sub,out⟩ := place_of_transcendental (layer d k j 1) tr
  apply out
  apply quadratic_mem (a:=⟨-b,sub _ (neg_mem y)⟩) (b:=⟨-a,sub _ (neg_mem x)⟩)
  change f.s^2 + -b*f.s + -a = 0
  rw [e]
  ring

theorem reflect_linear (am : f.AffineTurn) (σ : F →+* F)
    (keep : ∀ x ∈ layer d k j 1, σ x ∈ layer d k j 1) (hs : σ f.s = f.s)
    {y : F} (hy : f.W 1 y) : f.W 1 (σ y) := by
  obtain ⟨a,b,x,z,e⟩ := hy.to_linear am
  rw [e,map_add,map_mul,hs]
  exact (W.of_mem (keep _ x)).add (W.left (keep _ z) W.rad)

theorem no_affine_escape (top : f.TopDrop) (ds : f.W 1 (d f.s)) (am : f.AffineTurn)
    {c : F} (hc : c ∈ layer d k j 1) (el : f.W 1 (f.ell - c*f.s^2))
    (σ : F →+* F) (keep : ∀ x ∈ layer d k j 1, σ x ∈ layer d k j 1)
    (hn : σ f.N = f.N) (hs : σ f.s = f.s)
    (he : σ f.ell = d f.s/f.N - f.s^2/f.N^2 - f.ell) :
    IsAlgebraic (layer d k j 1) f.s := by
  by_contra tr
  apply f.no_radial_square tr am
  have half := ds.div f.Nz_mem.1
  have low : f.W 1 f.ell := by
    rcases f.head_zero top tr am hc el with h0|h1
    · simpa only [h0,zero_mul,sub_zero] using el
    · have q : c = -1 / f.N^2 := (eq_div_iff (pow_ne_zero _ f.N_ne)).mpr
        (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left h1)
      have aux : f.W 1 (f.ell + f.s^2/f.N^2) := by
        convert el using 1
        rw [q]
        ring
      have z := f.reflect_linear am σ keep hs aux
      rw [map_add,map_div₀,map_pow,map_pow,hn,hs,he] at z
      convert half.sub z using 1
      ring
  have y := f.reflect_linear am σ keep hs low
  rw [he] at y
  have frac : f.W 1 (f.s^2/f.N^2) := by
    convert (half.sub y).sub low using 1
    ring
  simpa only [div_mul_cancel₀ _ (pow_ne_zero 2 f.N_ne)] using
    frac.right (pow_mem f.Nz_mem.1 2)

end QSR.Integration.Ord.AxisField.Fiber
