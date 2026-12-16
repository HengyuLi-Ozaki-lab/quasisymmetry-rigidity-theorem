import Weight29

/-! A cubic error in the weight filtration is at most linear in ell.
Do not assume the integrality of the scaled ell to prove this. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
open IsLocalRing
set_option maxHeartbeats 1300000

variable {F : Type*} [Field F] [Algebra ℂ F] {d : Derivation ℂ F F} {k j : F}
    {f : Fiber d k j} {V : ValuationSubring F}

theorem W.linear_scaled {n : ℕ} {x : F} (hx : f.W n x)
    (EV : ∀ x ∈ layer d k j 1, x ∈ V) (c : Scale V f.s f.m) (hn : n < 4) :
    ∃ a b : V, (c.e:F)^n*x = (a:F)*((c.e:F)^2*f.ell) + (b:F) ∧
      (n < 2 → a = 0) := by
  induction hx with
  | @base x mem =>
    exact ⟨0,⟨x,EV x mem⟩,by simp,fun _ => rfl⟩
  | rad => exact ⟨0,c.s,by simp [c.first],fun _ => rfl⟩
  | turn => exact ⟨0,c.m,by simp [c.second],fun _ => rfl⟩
  | jerk => exact ⟨1,0,by simp,by omega⟩
  | @up n m x h le ih =>
    obtain ⟨a,b,e,small⟩ := ih (by omega)
    refine ⟨c.e^(m-n)*a,c.e^(m-n)*b,?_,fun hm => by rw [small (by omega),mul_zero]⟩
    change (c.e:F)^m*x =
      ((c.e:F)^(m-n)*(a:F))*((c.e:F)^2*f.ell) + (c.e:F)^(m-n)*(b:F)
    calc
      _ = (c.e:F)^ (m-n) * ((c.e:F)^n*x) := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel le]
      _ = _ := by rw [e]; ring
  | add h g ih ig =>
    obtain ⟨a,b,e,p⟩ := ih hn
    obtain ⟨u,v,r,q⟩ := ig hn
    refine ⟨a+u,b+v,?_,fun h => by rw [p h,q h,zero_add]⟩
    rw [mul_add,e,r]
    change _ = ((a:F)+(u:F))*((c.e:F)^2*f.ell)+((b:F)+(v:F))
    ring
  | @mul n m x y h g ih ig =>
    obtain ⟨a,b,e,p⟩ := ih (by omega)
    obtain ⟨u,v,r,q⟩ := ig (by omega)
    have eq : (c.e:F)^(n+m)*(x*y) =
        ((a:F)*((c.e:F)^2*f.ell)+(b:F))*((u:F)*((c.e:F)^2*f.ell)+(v:F)) := by
      rw [← e,← r,pow_add]; ring
    refine ⟨a*v+u*b,b*v,?_,fun hl => by rw [p (by omega),q (by omega)]; simp⟩
    rw [eq]
    change _ = ((a:F)*(v:F)+(u:F)*(b:F))*((c.e:F)^2*f.ell)+(b:F)*(v:F)
    rcases (show n < 2 ∨ m < 2 by omega) with h|h
    · rw [p h]; simp; ring
    · rw [q h]; simp; ring

def TopDrop (f : Fiber d k j) : Prop :=
  f.W 3 (f.ell * (f.N^2*f.ell + f.s^2))

theorem TopDrop.scaled (h : f.TopDrop) (EV : ∀ x ∈ layer d k j 1, x ∈ V)
    (c : Scale V f.s f.m) :
    ∃ a b : V, ((c.e:F)^2*f.ell) * (f.N^2*((c.e:F)^2*f.ell)+(c.s:F)^2) =
      (c.e:F) * ((a:F)*((c.e:F)^2*f.ell)+(b:F)) := by
  obtain ⟨a,b,eq,_⟩ := W.linear_scaled h EV c (by decide)
  exact ⟨a,b,by rw [←eq,c.first]; ring⟩

theorem TopDrop.monic (h : f.TopDrop) (EV : ∀ x ∈ layer d k j 1, x ∈ V)
    (c : Scale V f.s f.m) :
    ∃ a b : V, ((c.e:F)^2*f.ell)^2 + (a:F)*((c.e:F)^2*f.ell) + (b:F) = 0 := by
  obtain ⟨a,b,eq⟩ := h.scaled EV c
  let v : V := ⟨(f.N^2)⁻¹,EV _ (inv_mem (pow_mem f.Nz_mem.1 2))⟩
  refine ⟨(c.s^2-c.e*a)*v,-(c.e*b)*v,?_⟩
  change _ + (((c.s:F)^2-(c.e:F)*(a:F))*(f.N^2)⁻¹)*_ + (-((c.e:F)*(b:F))*(f.N^2)⁻¹) = 0
  have hn := f.N_ne
  field_simp
  linear_combination eq

theorem TopDrop.res (h : f.TopDrop) (EV : ∀ x ∈ layer d k j 1, x ∈ V)
    (c : Scale V f.s f.m) {l : V} (el : (l:F) = (c.e:F)^2*f.ell) :
    residue V l * ((reduceBase EV ⟨f.N,f.Nz_mem.1⟩)^2*residue V l + (residue V c.s)^2) = 0 := by
  obtain ⟨a,b,eq⟩ := h.scaled EV c
  let n := restrictBase EV ⟨f.N,f.Nz_mem.1⟩
  have r : l * (n^2*l+c.s^2) = c.e * (a*l+b) := by
    apply Subtype.ext
    change (l:F)*(f.N^2*(l:F)+(c.s:F)^2) = (c.e:F)*((a:F)*(l:F)+(b:F))
    rwa [el]
  have e := congrArg (residue V) r
  simp only [map_mul,map_add,map_pow,c.small,zero_mul] at e
  exact e

end QSR.Integration.Ord.AxisField.Fiber
