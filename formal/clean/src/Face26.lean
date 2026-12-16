import BoundaryJet26
import SectionJet26

/-! Residual tests at one orientation of the weighted boundary.
The three alternatives use different and explicitly stated jet orders. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open IsLocalRing
set_option maxHeartbeats 1300000

variable {R : Type*} [CommRing R] [IsLocalRing R]

def FaceRows (e s m l : R) (N z : ResidueField R) : Prop :=
  let S := residue R s
  let M := residue R m
  residue R l = 0 →
    (S = 0 → M ≠ 0 → ∃ c : ResidueField R, c ≠ 0 ∧
      c * (N/z + z) = 0 ∧ c * M * (z - N/z) = 0) ∧
    (S ≠ 0 → M ≠ 0 → ∃ A B C : ResidueField R,
      BoundaryJets M (M*N/S) z (S/M/z) A B C) ∧
    (S ≠ 0 → M = 0 → ∃ a k l₁ m₁ d g h : ResidueField R, a ≠ 0 ∧ k ≠ 0 ∧
      SectionJets e l m (-2*N^2*S^2) (4*a*N^2*S^3/(k^2*z))
        (3*N^2*a^2*S^4/(32*k^4*z^2)) l₁ m₁ d g h)

theorem FaceRows.zero [CharZero (ResidueField R)] {e s m l : R} {N z : ResidueField R}
    (rows : FaceRows e s m l N z) (he : residue R e = 0)
    (hl : residue R l = 0) (scale : residue R s ≠ 0 ∨ residue R m ≠ 0)
    (hn : N ≠ 0) (hz : z ≠ 0) : e = 0 := by
  obtain ⟨a,b,c⟩ := rows hl
  by_cases hs : residue R s = 0
  · have hm := scale.resolve_left (not_not.mpr hs)
    obtain ⟨v,hv,v0,v1⟩ := a hs hm
    exact (boundary_zero_slope hz hm hv v0 v1).elim
  by_cases hm : residue R m = 0
  · obtain ⟨A,k,l₁,m₁,d,g,h,hA,hk,jets⟩ := c hs hm
    exact (fiber_jet_rows he hl hm hn hs hA hk hz jets).zero
  obtain ⟨A,B,C,q⟩ := b hs hm
  exact (q.exclude hm hz).elim

theorem both_faces [CharZero (ResidueField R)] {e s m l w v : R} {N z : ResidueField R}
    (he : residue R e = 0) (hw : residue R w = 0)
    (scale : s = 1 ∨ m = 1) (hn : N ≠ 0) (hz : z ≠ 0)
    (inv : residue R v = N⁻¹)
    (top : residue R l * (N^2*residue R l + (residue R s)^2) = 0)
    (left : FaceRows e s m l N z)
    (right : FaceRows e s (s*v-m) (w*v-(s*v)^2-l) N (N/z)) : e = 0 := by
  have alt : residue R s ≠ 0 ∨ residue R m ≠ 0 := by
    rcases scale with s1|m1
    · left; simp [s1]
    · right; simp [m1]
  rcases mul_eq_zero.mp top with hl|hl
  · exact left.zero he hl alt hn hz
  have rest : residue R (w*v-(s*v)^2-l) = 0 := by
    rw [map_sub,map_sub,map_mul,map_pow,map_mul,hw,zero_mul,inv]
    field_simp [hn]
    linear_combination -hl
  have good : residue R s ≠ 0 ∨ residue R (s*v-m) ≠ 0 := by
    by_cases h : residue R s = 0
    · right
      simpa [h] using alt.resolve_left (not_not.mpr h)
    exact .inl h
  exact right.zero he rest good hn (div_ne_zero hn hz)

end QSR.Integration.Ord.AxisField
