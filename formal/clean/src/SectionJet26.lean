import Section26

/-! First-order certificate for the local section calculation.
At e=l=m=0 in the residue field, every element of (e,l,m)² can be
absorbed into the three coefficients without changing their residues.
This step uses neither Noetherianity nor discrete valuations. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] {e l m v : R}

/-- The second-order remainder admits a decomposition with all three
coefficients in the maximal ideal. -/
theorem section_remainder (he : residue R e = 0) (hl : residue R l = 0)
    (hm : residue R m = 0) (hv : v ∈ (Ideal.span ({e,l,m} : Set R))^2) :
    ∃ x y z : R, residue R x = 0 ∧ residue R y = 0 ∧ residue R z = 0 ∧
      x*e + y*l + z*m = v := by
  have incl : Ideal.span ({e,l,m} : Set R) ≤ maximalIdeal R :=
    Ideal.span_le.mpr (Set.insert_subset ((residue_eq_zero_iff _).mp he)
      (Set.insert_subset ((residue_eq_zero_iff _).mp hl)
        (Set.singleton_subset_iff.mpr ((residue_eq_zero_iff _).mp hm))))
  rw [pow_two] at hv
  have kv : v ∈ maximalIdeal R * Ideal.span ({e,l,m} : Set R) :=
    Ideal.mul_mono incl le_rfl hv
  rw [Ideal.span_insert e,Ideal.span_insert l,Ideal.mul_sup,Ideal.mul_sup] at kv
  obtain ⟨a,ha,bc,hbc,abc⟩ := Submodule.mem_sup.mp kv
  obtain ⟨b,hb,c,hc,bc'⟩ := Submodule.mem_sup.mp hbc
  obtain ⟨x,hx,ex⟩ := Ideal.mem_mul_span_singleton.mp ha
  obtain ⟨y,hy,ey⟩ := Ideal.mem_mul_span_singleton.mp hb
  obtain ⟨z,hz,ez⟩ := Ideal.mem_mul_span_singleton.mp hc
  exact ⟨x,y,z,(residue_eq_zero_iff _).mpr hx,(residue_eq_zero_iff _).mpr hy,
    (residue_eq_zero_iff _).mpr hz,by rw [add_assoc,ex,ey,ez,bc',abc]⟩

/-- One residual equation, checked modulo the square of the section ideal.
For example, if the exact row is a linear form plus a remainder, its
vanishing places the linear form in the square ideal. -/
def SectionJetRow (e l m : R) (a b c : ResidueField R) : Prop :=
  ∃ A B C : R, residue R A = a ∧ residue R B = b ∧ residue R C = c ∧
    A*e + B*l + C*m ∈ (Ideal.span ({e,l,m} : Set R))^2

variable {a b c f unit l₁ m₁ d g h : ResidueField R}

theorem SectionJetRow.of_eq {A B C : R}
    (ha : residue R A = a) (hb : residue R B = b) (hc : residue R C = c)
    (row : A*e + B*l + C*m + v = 0)
    (hv : v ∈ (Ideal.span ({e,l,m} : Set R))^2) : SectionJetRow e l m a b c :=
  ⟨A,B,C,ha,hb,hc,by rw [eq_neg_of_add_eq_zero_left row]; exact Submodule.neg_mem _ hv⟩

theorem SectionJetRow.exact_row (H : SectionJetRow e l m a b c)
    (he : residue R e = 0) (hl : residue R l = 0) (hm : residue R m = 0) :
    ∃ A B C : R, A*e + B*l + C*m = 0 ∧
      residue R A = a ∧ residue R B = b ∧ residue R C = c := by
  obtain ⟨A,B,C,ha,hb,hc,hv⟩ := H
  obtain ⟨x,y,z,hx,hy,hz,eq⟩ := section_remainder he hl hm hv
  refine ⟨A-x,B-y,C-z,?_,?_,?_,?_⟩
  · linear_combination -eq
  · rw [map_sub,ha,hx,sub_zero]
  · rw [map_sub,hb,hy,sub_zero]
  · rw [map_sub,hc,hz,sub_zero]

def SectionJets (e l m : R) (b f unit l₁ m₁ d g h : ResidueField R) : Prop :=
  SectionJetRow e l m (-b*l₁) b 0 ∧
  SectionJetRow e l m (-d*l₁ - f*m₁) d f ∧
  SectionJetRow e l m (unit - g*l₁ - h*m₁) g h

theorem SectionJets.linear (H : SectionJets e l m b f unit l₁ m₁ d g h)
    (he : residue R e = 0) (hl : residue R l = 0) (hm : residue R m = 0) :
    SectionLinear e l m b f unit l₁ m₁ d g h := by
  obtain ⟨A₀,A₁,A₂,A,a₀,a₁,a₂⟩ := H.1.exact_row he hl hm
  obtain ⟨B₀,B₁,B₂,B,b₀,b₁,b₂⟩ := H.2.1.exact_row he hl hm
  obtain ⟨C₀,C₁,C₂,C,c₀,c₁,c₂⟩ := H.2.2.exact_row he hl hm
  exact ⟨A₀,A₁,A₂,B₀,B₁,B₂,C₀,C₁,C₂,A,B,C,a₀,a₁,a₂,b₀,b₁,b₂,c₀,c₁,c₂⟩

theorem SectionJets.rows (H : SectionJets e l m b f unit l₁ m₁ d g h)
    (he : residue R e = 0) (hl : residue R l = 0) (hm : residue R m = 0)
    (hb : b ≠ 0) (hf : f ≠ 0) (hu : unit ≠ 0) : SectionRows e l m :=
  (H.linear he hl hm).rows hb hf hu

theorem fiber_jet_rows [CharZero (ResidueField R)] {N s k z : ResidueField R}
    (he : residue R e = 0) (hl : residue R l = 0) (hm : residue R m = 0)
    (hN : N ≠ 0) (hs : s ≠ 0) (ha : a ≠ 0) (hk : k ≠ 0) (hz : z ≠ 0)
    (H : SectionJets e l m (-2*N^2*s^2) (4*a*N^2*s^3/(k^2*z))
      (3*N^2*a^2*s^4/(32*k^4*z^2)) l₁ m₁ d g h) : SectionRows e l m :=
  FiberSection.rows (H.linear he hl hm) hN hs ha hk hz

end QSR.Integration.Ord.AxisField
