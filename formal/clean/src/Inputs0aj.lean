import Level0aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 260000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}
open Time0s EndW0r Time0t
variable {β : ℚ} {l : ℕ} {C T α : ResidueField O}

theorem Level.slots (g : Level h O s i t ι β l C T α) (r : Remaining)
    (van : l=3 → m.lam=0 ∧ r.p₂ 1=0) (j : ℕ) (hj : j<62) :
    Image O (g.data r) (s^grade l j*t^wp j*(s*ShearGd.Z h i)^wn j*tag h r i j) (column j) := by
  let ρ := g.data r
  let z := s*ShearGd.Z h i
  have ns := g.ns
  have nz := g.nz
  have lit : Correct ρ 1 (.lit 1) := by simpa only [Nat.cast_one] using Correct.lit ρ 1
  by_cases h41 : j=41
  · subst j
    change Image O ρ (s^(1:ℤ)*t^(0:ℤ)*z^(-1:ℤ)*ShearGd.Z h i) (.lit 1)
    have calc0 : s^(1:ℤ)*t^(0:ℤ)*z^(-1:ℤ)*ShearGd.Z h i=1 := by
      rw [zpow_one,zpow_zero,zpow_neg_one]
      unfold z
      field_simp
    rw [calc0]
    exact ⟨_,Reduces.one O,lit⟩
  by_cases low : j<41
  · by_cases h0 : j=0
    · subst j
      rw [show grade l 0=0 by simp [grade]]
      change Image O ρ (s^(0:ℤ)*t^(0:ℤ)*z^(0:ℤ)*1) (.lit 1)
      rw [zpow_zero,zpow_zero,zpow_zero,mul_one,mul_one,mul_one]
      exact ⟨_,Reduces.one O,lit⟩
    by_cases h1 : j=1
    · subst j
      change Image O ρ (s^(1:ℤ)*t^(0:ℤ)*z^(0:ℤ)*Z₂ h i) (.lit 1)
      rw [zpow_one,zpow_zero,zpow_zero,mul_one,mul_one]
      exact ⟨_,g.zw,lit⟩
    rw [show wp j=0 by rw [wp,if_neg (by omega)],show wn j=0 by rw [wn,if_neg (by omega)],
      zpow_zero,zpow_zero,mul_one,mul_one]
    by_cases good : 2≤j ∧ j≤8
    · obtain ⟨lo,hi⟩ := good
      rw [show column j=.atom j by interval_cases j <;> rfl]
      have eq : grade l j=0 ∨ (j=4 ∨ j=7) ∧ l=3 := by
        rw [grade,if_neg (by omega),if_pos (by omega)]
        split
        · right;tauto
        left;rfl
      have reg (u : ℝ) (v : ℕ) (pr : ρ v=label g.co u) :
          Image O ρ (realInclusion u) (.atom v) :=
        ⟨label g.co u,g.co.specialize _,by rw [←pr];exact Correct.atom _ _⟩
      rcases eq with hz | ⟨hj0,hn⟩
      · rw [hz,zpow_zero,one_mul]
        interval_cases j
        · exact reg m.a 2 rfl
        · exact reg m.b 3 rfl
        · exact reg m.lam 4 rfl
        · exact reg r.K₀ 5 rfl
        · exact reg (r.p₂ 0) 6 rfl
        · exact reg (r.p₂ 1) 7 rfl
        · exact reg (r.p₂ 2) 8 rfl
      have zero : tag h r i j=0 := by
        obtain ⟨p1,p2⟩ := van hn
        rcases hj0 with rfl|rfl
        · change realInclusion m.lam=0;rw [p1,map_zero]
        · change realInclusion (r.p₂ 1)=0;rw [p2,map_zero]
      rw [zero,mul_zero]
      have z0 : ρ j=0 := by
        obtain ⟨p1,p2⟩ := van hn
        rcases hj0 with rfl|rfl
        · change label g.co m.lam=0;rw [p1,Fiber0ah.label,Complex.ofReal_zero,map_zero]
        · change label g.co (r.p₂ 1)=0;rw [p2,Fiber0ah.label,Complex.ofReal_zero,map_zero]
      refine ⟨0,Reduces.zero O,?_⟩
      rw [←z0]
      exact Correct.atom ρ j
    rw [show column j=.bad by rw [column,if_neg (by omega),if_neg good,if_pos (by omega)]]
    by_cases mid : 9≤j ∧ j≤16
    · obtain ⟨lo,hi⟩ := mid
      have zero : grade l j=0 := by
        rw [grade,if_neg (by omega),if_pos (by omega),if_neg (by omega)]
      rw [zero,zpow_zero,one_mul]
      have keep0 : tag h r i j∈O := by
        interval_cases j
        · exact g.co (r.m₂ 0:ℂ)
        · exact g.co (r.m₂ 1:ℂ)
        · exact g.co (r.m₂ 2:ℂ)
        · exact g.co (r.f₃ 0:ℂ)
        · exact g.co (r.f₃ 1:ℂ)
        · exact g.co (r.f₃ 2:ℂ)
        · exact g.co (r.f₃ 3:ℂ)
        · exact g.co (r.n₂:ℂ)
      exact ⟨_,Reduces.self (⟨_,keep0⟩:O),by intro h;contradiction⟩
    have mk : tag h r i j=0 := by
      rw [tag,if_neg h0,if_neg h1,if_neg (by omega),if_neg h41,if_neg (by omega),if_neg (by omega)]
    rw [mk,mul_zero]
    exact ⟨0,Reduces.zero O,by intro h;contradiction⟩
  have lower : 42≤j := by omega
  simp only [grade,wp,wn,tag,column,if_neg (show j≠0 by omega),if_neg (show j≠1 by omega),
    if_neg (show ¬(j=1 ∨ j=41) by omega),if_neg (show ¬(j=0 ∨ j=1 ∨ j=41) by omega),
    if_neg (show ¬(2≤j ∧ j≤16) by omega),if_neg (show ¬(2≤j ∧ j≤8) by omega),
    if_neg (show ¬j<42 by omega),if_neg h41]
  by_cases lt : j<52
  · simp only [if_pos lt,if_pos (And.intro lower lt),if_neg (show ¬(j=41 ∨ 52≤j) by omega),
      zpow_natCast,zpow_neg_one,zpow_zero,mul_one]
    rw [show j-41=j-42+1 by omega,pow_succ]
    convert g.pjets r (j-42) using 1
    ring
  simp only [if_neg lt,if_neg (show ¬(42≤j ∧ j<52) by omega),if_pos (show j=41 ∨ 52≤j by omega),
    if_pos (show 52≤j ∧ j<62 by omega),zpow_natCast,zpow_zero,zpow_neg_one,mul_one]
  rw [show j-51=j-52+1 by omega,pow_succ]
  convert g.njets r (j-52) using 1
  field_simp
  ring

theorem Level.table (g : Level h O s i t ι β l C T α) (r : Remaining)
    (van : l=3 → m.lam=0 ∧ r.p₂ 1=0) :
    Table O s t (s*ShearGd.Z h i) l (tag h r i) (g.data r) := by
  let ρ := g.data r
  have nz : basis ρ≠0 :=
    mul_ne_zero one_ne_zero ((map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  have m0 := g.slots r van
  have fr : Frame O s t (s*ShearGd.Z h i) (grade l) wp wn (tag h r i) := by
    refine ⟨g.co,g.ts,g.tt,g.zz,g.ns,g.nt,mul_ne_zero g.ns g.nz,tag_ne h r i,?_,?_⟩
    · rw [show grade l 0=0 by simp [grade],show grade l 2=0 by simp [grade]]
      change (s^((0:ℤ)+0)*t^((0:ℤ)+0)*(s*ShearGd.Z h i)^((0:ℤ)+0)*(1*realInclusion m.a))⁻¹∈O
      rw [add_zero,zpow_zero,zpow_zero,zpow_zero,one_mul,one_mul,one_mul,one_mul]
      simpa only [map_inv₀] using g.co ((m.a:ℂ)⁻¹)
    intro j hj
    obtain ⟨u,hu,_⟩ := m0 j hj
    exact as_member hu
  refine ⟨fr,nz,⟨_,g.rs,Correct.atom ρ 12⟩,?_,m0⟩
  convert g.iz using 1
  have ns := g.ns
  have nz' := g.nz
  field_simp

end QSR.Integration.Ord.AxisField.Lower.Double0aj
