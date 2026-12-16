import Nonzero39

/-! The coefficient of m^4 is the only coefficient needed over a
valuation subring in which s is finite. No residue derivation is used. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
open IsLocalRing
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000
variable {F : Type} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    (f : Fiber d k j) {O : ValuationSubring F}

def VerticalRow : Prop :=
  ∃ U V T : F, f.W 3 U ∧ f.W 3 V ∧ f.W 2 T ∧
    (f.N/f.z+f.z)*f.m^4 = U+f.s*V+f.ell*T

def VerticalPoint (c : Scale O f.s f.m) (l w : O) : Prop :=
  c.m = 1 ∧ residue O c.s = 0 ∧ (l:F) = (c.e:F)^2*f.ell ∧ residue O l = 0 ∧
    (w:F) = (c.e:F)^2*d f.s ∧ residue O w = 0

theorem short_lift (EV : ∀ x ∈ layer d k j 1, x ∈ O) (c : Scale O f.s f.m)
    {l : O} (eq : (l:F) = (c.e:F)^2*f.ell) {n : ℕ} {x : F} (hx : f.W n x) (hn : n < 4) :
    ∃ v : O, (v:F) = (c.e:F)^n*x := by
  obtain ⟨a,b,h,_⟩ := W.linear_scaled hx EV c hn
  exact ⟨a*l+b,show (a:F)*(l:F)+(b:F) = _ by rw [eq,h]⟩

theorem vertical_zero (row : f.VerticalRow) (EV : ∀ x ∈ layer d k j 1, x ∈ O)
    {c : Scale O f.s f.m} {l w : O} (pt : f.VerticalPoint c l w) :
    let N := reduceBase EV ⟨f.N,f.Nz_mem.1⟩
    let z := reduceBase EV ⟨f.z,f.Nz_mem.2⟩
    N/z+z = 0 := by
  obtain ⟨U,V,T,hU,hV,hT,h⟩ := row
  obtain ⟨hm,hs,el,hl,_⟩ := pt
  obtain ⟨u,eu⟩ := f.short_lift EV c el hU (by decide)
  obtain ⟨v,ev⟩ := f.short_lift EV c el hV (by decide)
  obtain ⟨t,et⟩ := f.short_lift EV c el hT (by decide)
  let N : layer d k j 1 := ⟨f.N,f.Nz_mem.1⟩
  let z : layer d k j 1 := ⟨f.z,f.Nz_mem.2⟩
  have a : restrictBase EV (N/z+z) * c.m^4 = c.e*u+c.s*v+l*t := by
    apply Subtype.ext
    change (f.N/f.z+f.z)*(c.m:F)^4 = (c.e:F)*(u:F)+(c.s:F)*(v:F)+(l:F)*(t:F)
    rw [eu,ev,et,el,c.first,c.second]
    linear_combination (c.e:F)^4*h
  have b : reduceBase EV (N/z+z) = 0 := by
    rw [hm,one_pow,mul_one] at a
    change residue O (restrictBase EV (N/z+z)) = 0
    rw [a]
    simp only [map_add,map_mul,c.small,hs,hl,zero_mul,add_zero]
  rw [map_add,map_div₀] at b
  exact b

end QSR.Integration.Ord.AxisField.Fiber
