import Reduction
import ProjectionSplit

/-! From uneliminated products, including a common unknown density coefficient,
to the six rows. No differential geometry is assumed of the array type. -/
noncomputable section
namespace QSR.Projection.Gauged
variable {K ι : Type*} [Field K] {d : ℕ}

structure Factors (K ι : Type*) where
  P : ι → Series (Vec K)
  V : ι → Series (Vec K)
  N : ι → Series (Vec K)
  B : ι → Series (Vec K)
  common : ℕ → K

/-- Only the factors get a change rule. None of the four product equations
occurs as a change rule. The coefficient common to I and M is independent
of arclength, and unused below d=4. -/
structure FactorLaw (c : Params K ι) (P : ι → Series (Vec K))
    (r : Position K ι d) (f : Factors K ι) : Prop where
  low : d ≠ 4 → ∀ j, f.common j = 0
  num : ∀ (j : Fin (d+1)) s, Change (f.N s) (numerator c d P s) d j.val eT
    (deltaB (frame c) r j.val s + scale (f.common j.val) eT)
  rad : ∀ (j : Fin (d+1)) s, Change (radial (f.P s)) (radial (restrict d (P s))) d j.val 0
    (scale d (posVec r s j.val))
  vel : ∀ (j : Fin (d+1)) s, Change (f.V s) (restrict d (arc c P s)) d j.val eT
    (deltaV (frame c) r j.val s)
  px : ∀ (j : Fin d) s, Change (dX (f.P s)) (dX (restrict d (P s))) (d-1) j.val (eX (frame c) s)
    (scale ((d:K)-j.val) (posVec r s j.val))
  py : ∀ (j : Fin d) s, Change (dY (f.P s)) (dY (restrict d (P s))) (d-1) j.val (eY (frame c) s)
    (scale ((j.val:K)+1) (posVec r s (j.val+1)))
  bx : ∀ (j : Fin d) s, Change (dX (f.B s)) (dX (magnetic c d P s)) (d-1) j.val ((frame c).BX s)
    (scale ((d:K)-j.val) (deltaB (frame c) r j.val s))
  byCol : ∀ (j : Fin d) s, Change (dY (f.B s)) (dY (magnetic c d P s)) (d-1) j.val ((frame c).BY s)
    (scale ((j.val:K)+1) (deltaB (frame c) r (j.val+1) s))

structure Products (c : Params K ι) (d : ℕ) (f : Factors K ι) : Prop where
  rad : ∀ (j : Fin (d+1)) s, conv dot (f.N s) (radial (f.P s)) d j.val =
    conv (· * ·) (density c) (radialTarget c) d j.val
  lng : ∀ (j : Fin (d+1)) s, conv dot (f.N s) (f.V s) d j.val =
    conv (· * ·) (density c) (strengthPair c) d j.val + f.common j.val
  vol : ∀ (j : Fin d) s, conv dot (f.V s) (conv cross (dX (f.P s)) (dY (f.P s))) (d-1) j.val =
    density c (d-1) j.val
  rot : ∀ (j : Fin d) s, conv dot (dX (f.B s)) (dY (f.P s)) (d-1) j.val -
    conv dot (dY (f.B s)) (dX (f.P s)) (d-1) j.val = curlTarget c (d-1) j.val

private theorem vel_sub {p q : Series (Vec K)} {i : ℕ} {v : Vec K}
    (h : Change p q d i eT v) (hd : 2 ≤ d) :
    Change p q (d-1) i eT 0 := by
  exact ⟨⟨fun n hn => h.same n (by omega),h.axis⟩,h.origin,sub_eq_zero.mpr (h.same _ (by omega) _)⟩

theorem common_cancel (x y : Vec K) (m : K) :
    dot (x + scale m eT) eT + dot eT y = dot eT y + dot x eT + m := by
  simp [dot,scale,eT]
  ring

theorem endpoint_of_products {c : Params K ι} {P : ι → Series (Vec K)}
    {r : Position K ι d} {f : Factors K ι} (hd : 2 ≤ d)
    (h : FactorLaw c P r f) (p : Products c d f) :
    Endpoint (frame c) (lower c d P) r := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j s
    have diff := radial_split (by omega : 0 < d) (h.num j s) (h.rad j s)
    simp only [lower,← diff,p.rad]
    ring
  · intro j s
    have diff := dot_split (by omega : 0 < d) (h.num j s) (h.vel j s)
    rw [p.lng,common_cancel] at diff
    simp only [lower,lngEnd]
    linear_combination -diff
  · intro j s
    have hv := vel_sub (h.vel ⟨j.val,by omega⟩ s) hd
    have diff := determinant_split (r:=r) (f:=frame c) (j:=j) (s:=s) hd hv (h.px j s) (h.py j s)
    simp only [lower,← diff,p.vol]
    ring
  · intro i hi s
    let j : Fin d := ⟨i,hi⟩
    have diff := exterior_split (r:=r) (f:=frame c) (j:=i) (s:=s) hd
      (h.px j s) (h.py j s) (h.bx j s) (h.byCol j s)
    rw [show i = j.val from rfl] at diff
    rw [p.rot j s] at diff
    simp only [atY,dif_pos hi,lower]
    change _ + rotEnd (frame c) r j.val s = 0
    rw [← diff]
    dsimp [j]
    ring

def TaylorLayers (c : Params K ι) : Prop :=
  ∃ (p : Position K ι 2) (q : Position K ι 3) (r : Position K ι 4) (f g h : Factors K ι),
    FactorLaw c (pos c (emptyPos 2) (emptyPos 3)) p f ∧ Products c 2 f ∧
    FactorLaw c (pos c p (emptyPos 3)) q g ∧ Products c 3 g ∧
    FactorLaw c (pos c p q) r h ∧ Products c 4 h

theorem layers_to_tensors {c : Params K ι} (t : TaylorLayers c) :
    ∃ p q r, FourTensors c p q r := by
  obtain ⟨p,q,r,_,_,_,f,x,g,y,h,z⟩ := t
  exact ⟨p,q,r,endpoint_of_products le_rfl f x,endpoint_of_products (by decide) g y,
    endpoint_of_products (by decide) h z⟩

end QSR.Projection.Gauged

namespace QSR.Integration
open QSR.LocalJet QSR.Target QSR.Projection.Gauged

def TaylorLift : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u →
    (∃ m : Mark Ω B ψ, Ready u m) →
    ∃ (m : Mark Ω B ψ) (r : Remaining), Ready u m ∧ TaylorLayers (m.params r)

theorem chartLift_of_taylorLift (h : TaylorLift) : ChartLift := by
  intro Ω B p ψ u ho he q a
  obtain ⟨m,r,c,t⟩ := h Ω B p ψ u ho he q a
  exact ⟨m,c,r,layers_to_tensors t⟩

theorem conjectureA_of_taylor_exclusion_collar
    (t : TaylorLift) (ex : ExcludeRows) (cb : CollarBound) : ConjectureA :=
  conjectureA_of_lift_exclusion_collar (chartLift_of_taylorLift t) ex cb

end QSR.Integration
