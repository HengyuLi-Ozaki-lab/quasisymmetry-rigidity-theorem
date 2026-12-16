import JetTower15

/-! A field-theoretic version of the two principal equations. The pivot
need be a nonzero field element only. No statement about its value at
every real time is necessary. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
variable {F : Type*} [Field F] [Algebra ℂ F]
variable {d : Derivation ℂ F F} {x y : F}

structure Principal (d : Derivation ℂ F F) (x y : F) where
  p : F
  q : F
  c : F
  e : F
  r : F
  t : F
  hp : p ∈ layer d x y 1
  hq : q ∈ layer d x y 1
  hc : c ∈ layer d x y 1
  he : e ∈ layer d x y 1
  hr : r ∈ layer d x y 2
  ht : t ∈ layer d x y 3
  first : p*d^[3] x + q*d^[3] y + r = 0
  second : c*d^[4] x + e*d^[4] y + t = 0
  regular : p*e - q*c ≠ 0

theorem solve_pair {L : IntermediateField ℂ F} {p q c e r t u v : F}
    (hp : p ∈ L) (hq : q ∈ L) (hc : c ∈ L) (he : e ∈ L) (hr : r ∈ L) (ht : t ∈ L)
    (a : p*u + q*v + r = 0) (b : c*u + e*v + t = 0) (nz : p*e-q*c ≠ 0) :
    u ∈ L ∧ v ∈ L := by
  have hn := sub_mem (mul_mem hp he) (mul_mem hq hc)
  have hu : u = (q*t-e*r)/(p*e-q*c) := by
    apply (eq_div_iff nz).mpr
    linear_combination e*a - q*b
  have hv : v = (c*r-p*t)/(p*e-q*c) := by
    apply (eq_div_iff nz).mpr
    linear_combination p*b - c*a
  rw [hu,hv]
  exact ⟨div_mem (sub_mem (mul_mem hq ht) (mul_mem he hr)) hn,
    div_mem (sub_mem (mul_mem hc hr) (mul_mem hp ht)) hn⟩

namespace Principal
variable (a : Principal d x y)

def dr : F := d a.p*d^[3] x + d a.q*d^[3] y + d a.r

theorem tangent : a.p*d^[4] x + a.q*d^[4] y + a.dr = 0 := by
  have h := congrArg (fun z => d z) a.first
  simp only [Derivation.map_add,Derivation.map_zero,Derivation.leibniz,smul_eq_mul] at h
  unfold dr
  change a.p*d (d^[3] x) + a.q*d (d^[3] y) + _ = 0
  linear_combination h

theorem dr_mem : a.dr ∈ layer d x y 3 := by
  have le := layers_mono d x y (show 2 ≤ 3 by decide)
  have z := pair_mem d x y (show 3 ≤ 3 from le_rfl)
  exact add_mem (add_mem (mul_mem (le (deriv_layer d x y a.hp)) z.1)
    (mul_mem (le (deriv_layer d x y a.hq)) z.2)) (deriv_layer d x y a.hr)

include a in
theorem full : generated d x y = layer d x y 3 := by
  have le := layers_mono d x y (show 1 ≤ 3 by decide)
  obtain ⟨u,v⟩ := solve_pair (le a.hp) (le a.hq) (le a.hc) (le a.he)
    a.dr_mem a.ht a.tangent a.second a.regular
  exact closed_layer d x y u v

def chartSet (d : Derivation ℂ F F) (x y : F) (b : Bool) :=
  insert (if b then d^[3] y else d^[3] x) (finiteJets d x y 2)

def chart (d : Derivation ℂ F F) (x y : F) (b : Bool) :=
  IntermediateField.adjoin ℂ (chartSet d x y b)

theorem chart_iff {b : Bool} {L : IntermediateField ℂ F} :
    chart d x y b ≤ L ↔ (if b then d^[3] y else d^[3] x) ∈ L ∧ layer d x y 2 ≤ L := by
  simp only [chart,chartSet,layer,IntermediateField.adjoin_le_iff,Set.insert_subset_iff]
  rfl

include a in
theorem chart_full (b : Bool) (reg : (if b then a.p else a.q) ≠ 0) :
    generated d x y = chart d x y b := by
  rw [a.full]
  have h := chart_iff.mp (le_refl (chart d x y b))
  have le := (layers_mono d x y (show 1 ≤ 2 by decide)).trans h.2
  have hp := le a.hp
  have hq := le a.hq
  have hr := h.2 a.hr
  have three : d^[3] x ∈ chart d x y b ∧ d^[3] y ∈ chart d x y b := by
    cases b
    · change a.q ≠ 0 at reg
      have eq : d^[3] y = -(a.p*d^[3] x + a.r) / a.q := by
        apply (eq_div_iff reg).mpr
        linear_combination a.first
      exact ⟨h.1,eq.symm ▸ div_mem (neg_mem (add_mem (mul_mem hp h.1) hr)) hq⟩
    · change a.p ≠ 0 at reg
      have eq : d^[3] x = -(a.q*d^[3] y + a.r) / a.p := by
        apply (eq_div_iff reg).mpr
        linear_combination a.first
      exact ⟨eq.symm ▸ div_mem (neg_mem (add_mem (mul_mem hq h.1) hr)) hp,h.1⟩
  refine le_antisymm (layer_le d x y ?_) (chart_iff.mpr ⟨?_,layers_mono d x y (by decide)⟩)
  · intro j hj
    rcases hj.eq_or_lt with rfl | lt
    · exact three
    have mem := pair_mem d x y (show j ≤ 2 by omega)
    exact ⟨h.2 mem.1,h.2 mem.2⟩
  · have mem := pair_mem d x y (show 3 ≤ 3 from le_rfl)
    split
    · exact mem.2
    · exact mem.1

include a in
theorem seven : ∃ b : Bool, generated d x y = chart d x y b := by
  by_cases hp : a.p = 0
  · refine ⟨false,a.chart_full false ?_⟩
    change a.q ≠ 0
    intro h
    exact a.regular (by rw [hp,h,zero_mul,zero_mul,sub_zero])
  · exact ⟨true,a.chart_full true hp⟩

end Principal
end QSR.Integration.Ord.AxisField
