import Assembly64
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000

variable {F : Type} [Field F] {O : ValuationSubring F}

/-- Normalize by a unit in the same valuation ring, without changing either input. -/
theorem normalize66 {u v : F} (c : FastChart O u v) (e : residue O c.e = 0)
    (nz : residue O c.U ≠ 0) :
    ∃ c' : FastChart O u v, residue O c'.e = 0 ∧ c'.U = 1 := by
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit c.U).mp nz)
  have wn : w ≠ 0 := by
    intro wz
    rw [wz,mul_zero] at hw
    exact zero_ne_one hw
  have small : residue O (w*c.e) = 0 := by rw [map_mul,e,mul_zero]
  have unit : (w:F)*(c.U:F) = 1 := congrArg Subtype.val ((mul_comm _ _).trans hw)
  have first : (1:F) = ((w*c.e:O):F)*u := by
    change (1:F) = (w:F)*(c.e:F)*u
    rw [mul_assoc,← c.first,unit]
  have second : ((w*c.V:O):F) = ((w*c.e:O):F)*v := by
    change (w:F)*(c.V:F) = (w:F)*(c.e:F)*v
    rw [mul_assoc,← c.second]
  exact ⟨⟨w*c.e,1,w*c.V,mul_ne_zero wn c.ne,first,second,.inr ⟨small,.inl rfl⟩⟩,small,rfl⟩

theorem largest66 (O : ValuationSubring F) (x : Fin 10 → F) (nz : x 9 ≠ 0)
    (s : Finset (Fin 10)) : ∃ l, x l ≠ 0 ∧ ∀ i ∈ s, x i / x l ∈ O := by
  induction s using Finset.induction_on with
  | empty => exact ⟨9,nz,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨l,hl,good⟩ := ih
    by_cases a : x i / x l ∈ O
    · refine ⟨l,hl,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with eq|mem
      · exact eq.symm ▸ a
      · exact good j mem
    have ni : x i ≠ 0 := by
      intro eq
      apply a
      rw [eq,zero_div]
      exact O.zero_mem
    have b := (O.mem_or_inv_mem (x i/x l)).resolve_left a
    rw [inv_div] at b
    refine ⟨i,ni,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with eq|mem
    · rw [eq,div_self ni]
      exact O.one_mem
    · have p := O.mul_mem _ _ (good j mem) b
      rwa [div_mul_div_cancel₀ hl] at p

def Direction66 (O : ValuationSubring F) (x : Fin 10 → F) (s : F)
    (y : Fin 10 → ResidueField O) : Prop :=
  s ≠ 0 ∧ Reduces O s 0 ∧ (∀ i, Reduces O (x i/s) (y i)) ∧ ∃ i, y i = 1

theorem direction66 {x : Fin 10 → F} (nz : x 9 ≠ 0) (hx : ∀ i, Reduces O (x i) 0) :
    ∃ s y, Direction66 O x s y := by
  obtain ⟨l,hl,good⟩ := largest66 O x nz Finset.univ
  let q (i : Fin 10) : O := ⟨_,good i (Finset.mem_univ i)⟩
  refine ⟨x l,fun i => residue O (q i),hl,hx l,fun i => ⟨q i,rfl,rfl⟩,l,?_⟩
  have e : q l = 1 := Subtype.ext (div_self hl)
  exact (congrArg (residue O) e).trans (map_one _)

end QSR.Integration.Ord.AxisField.Fast
