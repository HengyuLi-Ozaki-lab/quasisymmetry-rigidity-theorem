import CompareBF
import AnchorBF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
namespace CornerBF

variable {O : ValuationSubring K} {σ : ℕ → K} {θ ρ : K}

theorem choice (O : ValuationSubring K) (x : K) (nx : x≠0) (s : Finset K) :
    ∃ y : K, y≠0 ∧ x/y∈O ∧ (∀ z∈s, z/y∈O) ∧ (y=x ∨ y∈s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨x,nx,by rw [div_self nx];exact O.one_mem,by simp,Or.inl rfl⟩
  | @insert u s _ ih =>
    obtain ⟨y,ny,xy,all,eq⟩ := ih
    by_cases m : u/y∈O
    · refine ⟨y,ny,xy,?_,eq.imp_right Finset.mem_insert_of_mem⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|t
      · exact m
      · exact all _ t
    · have nu : u≠0 := by
        intro z
        exact m (by rw [z,zero_div];exact O.zero_mem)
      have i := (O.mem_or_inv_mem (u/y)).resolve_left m
      rw [inv_div] at i
      have step (a : K) (h : a/y∈O) : a/u∈O := by
        have l := O.toSubring.mul_mem h i
        rwa [div_mul_div_cancel₀ ny] at l
      refine ⟨u,nu,step x xy,?_,Or.inr (Finset.mem_insert_self _ _)⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|t
      · rw [div_self nu];exact O.one_mem
      · exact step _ (all _ t)

noncomputable def anchorVal (b : Bool) (σ : ℕ → K) (j : ℕ) := (anchor b j).eval σ

structure Error (O : ValuationSubring K) (σ : ℕ → K) (ρ θ : K) : Prop where
  nt : θ≠0
  it : θ∈O
  a : σ 9/ρ^2/θ∈O
  z : σ 12/ρ^2/θ∈O
  x : (σ 10-coreBB σ)/ρ/θ∈O
  y : (σ 11+2*(coreBB σ)^2)/ρ^2/θ∈O
  max : θ=σ 9/ρ^2 ∨ θ=σ 12/ρ^2 ∨ θ=(σ 10-coreBB σ)/ρ ∨ θ=(σ 11+2*(coreBB σ)^2)/ρ^2

theorem select (c : Stage O (ρ^2) σ) (nr : ρ≠0) (sr : Reduces O ρ 0)
    (v : coreBB σ/ρ∈O) : ∃ θ, Error O σ ρ θ := by
  classical
  have f := CutBB.frame_at (squareFrame c nr sr)
  have b9 : σ 9/ρ^2 ∈ O := c.frame.ic
  have b12 : σ 12/ρ^2 ∈ O := f.val 12 (by decide)
  have b10 : σ 10/ρ∈O := by simpa only [show wt 10=1 from rfl,pow_one] using f.val 10 (by decide)
  have b11 : σ 11/ρ^2∈O := f.val 11 (by decide)
  have x : (σ 10-coreBB σ)/ρ∈O := by
    rw [sub_div]; exact O.toSubring.sub_mem b10 v
  have y : (σ 11+2*(coreBB σ)^2)/ρ^2∈O := by
    rw [add_div,mul_div_assoc,←div_pow]
    exact O.toSubring.add_mem b11 (O.toSubring.mul_mem (ofNat_mem _ 2) (O.pow_mem v 2))
  obtain ⟨θ,nt,a,s,m⟩ := choice O (σ 9/ρ^2) c.frame.nc
    {σ 12/ρ^2,(σ 10-coreBB σ)/ρ,(σ 11+2*(coreBB σ)^2)/ρ^2}
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  refine ⟨θ,nt,?_,a,s _ (by simp),s _ (by simp),s _ (by simp),m⟩
  rcases m with rfl|rfl|rfl|rfl
  · exact b9
  · exact b12
  · exact x
  · exact y

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
