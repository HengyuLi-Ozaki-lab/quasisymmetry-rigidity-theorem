import Field89
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F}

theorem largest90 (O : ValuationSubring F) (x : Fin 13 → F) (nz : x 12 ≠ 0)
    (s : Finset (Fin 13)) : ∃ l, x l ≠ 0 ∧ ∀ i ∈ s, x i / x l ∈ O := by
  induction s using Finset.induction_on with
  | empty => exact ⟨12,nz,by simp⟩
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

def Direction90 (O : ValuationSubring F) (x : Fin 13 → F) (s : F)
    (y : Fin 13 → ResidueField O) : Prop :=
  s ≠ 0 ∧ Reduces O s 0 ∧ (∀ i, Reduces O (x i/s) (y i)) ∧ ∃ i, y i = 1

theorem direction90 {x : Fin 13 → F} (nz : x 12 ≠ 0) (hx : ∀ i, Reduces O (x i) 0) :
    ∃ s y, Direction90 O x s y := by
  obtain ⟨l,hl,good⟩ := largest90 O x nz Finset.univ
  let q (i : Fin 13) : O := ⟨_,good i (Finset.mem_univ i)⟩
  refine ⟨x l,fun i => residue O (q i),hl,hx l,fun i => ⟨q i,rfl,rfl⟩,l,?_⟩
  have e : q l = 1 := Subtype.ext (div_self hl)
  exact (congrArg (residue O) e).trans (map_one _)


def Rows90 (a w l ν : F) (y : Fin 13 → F) : Prop :=
  (-5)*(y 0) + (2)*(y 1) + (5*a*w/2)*(y 12) = 0 ∧
  (3)*(y 0) + (-6)*(y 1) + (2)*(y 2) + (6*ν)*(y 6) + (-2*a*w)*(y 12) = 0 ∧
  (73/2)*(y 0) + (3)*(y 1) + (-7)*(y 2) + (2)*(y 3) + (6*ν)*(y 6) + (8*ν)*(y 7) + (3*a*w/4)*(y 12) = 0 ∧
  (-2089/8)*(y 0) + (79)*(y 1) + (5/2)*(y 2) + (-8)*(y 3) + (2)*(y 4) + (-2*ν)*(y 6) + (12*ν)*(y 7) + (10*ν)*(y 8) + (11*a*w/4)*(y 12) = 0 ∧
  (16833/16)*(y 0) + (-4937/8)*(y 1) + (579/4)*(y 2) + (3/2)*(y 3) + (-9)*(y 4) + (2)*(y 5) + (23*ν)*(y 6) + (20*ν)*(y 8) + (12*ν)*(y 9) + (-105*a*w/8)*(y 12) = 0 ∧
  (-9*ν)*(y 0) + (2*ν)*(y 1) + (-8)*(y 6) + (-2)*(y 7) + (-23*a*ν*w/2)*(y 12) = 0 ∧
  (18*ν)*(y 0) + (-12*ν)*(y 1) + (4*ν)*(y 2) + (-18)*(y 6) + (-10)*(y 7) + (-2)*(y 8) + (37*a*ν*w/2)*(y 12) = 0 ∧
  (-55*ν/2)*(y 0) + (27*ν)*(y 1) + (-19*ν)*(y 2) + (6*ν)*(y 3) + (5)*(y 6) + (-26)*(y 7) + (-12)*(y 8) + (-2)*(y 9) + (-147*a*ν*w/4)*(y 12) = 0 ∧
  (229*ν/2)*(y 0) + (-42*ν)*(y 1) + (45*ν)*(y 2) + (-30*ν)*(y 3) + (8*ν)*(y 4) + (-19/2)*(y 6) + (12)*(y 7) + (-35)*(y 8) + (-14)*(y 9) + (-2)*(y 10) + (157*a*ν*w/4)*(y 12) = 0 ∧
  (115/4)*(y 0) + (-35/2)*(y 1) + (14/3)*(y 2) + (17*ν)*(y 6) + (2*ν)*(y 7) + (2)*(y 11) + (-2*a*l*ν + 119*a*w/24)*(y 12) = 0 ∧
  (38/3)*(y 0) + (40)*(y 1) + (-125/6)*(y 2) + (14/3)*(y 3) + (27*ν/2)*(y 6) + (77*ν/3)*(y 7) + (2*ν)*(y 8) + (1/2)*(y 11) + (-a*l*ν/2 + 103*a*w/8)*(y 12) = 0 ∧
  (-6329/12)*(y 0) + (751/12)*(y 1) + (191/4)*(y 2) + (-145/6)*(y 3) + (14/3)*(y 4) + (100*ν/3)*(y 6) + (35*ν)*(y 7) + (103*ν/3)*(y 8) + (2*ν)*(y 9) + (-7/2)*(y 11) + (7*a*l*ν/2 - 1057*a*w/16)*(y 12) = 0 ∧
  (101503/32)*(y 0) + (-31409/24)*(y 1) + (1399/8)*(y 2) + (52)*(y 3) + (-55/2)*(y 4) + (14/3)*(y 5) + (-605*ν/6)*(y 6) + (103*ν/2)*(y 7) + (385*ν/6)*(y 8) + (43*ν)*(y 9) + (2*ν)*(y 10) + (37/4)*(y 11) + (-37*a*l*ν/4 + 3279*a*w/16)*(y 12) = 0

theorem obstruction90 {a w l ν : ResidueField O} {σ : F} {v : Fin 13 → F} {y : Fin 13 → ResidueField O}
    [CharZero (ResidueField O)] (nv : 2*ν^2=1) (na : a ≠ 0) (nw : w ≠ 0)
    (obs : Direction90 O v σ y) : ¬ Rows90 a w l ν y := by
  rintro ⟨P0,P1,P2,P3,P4,H0,H1,H2,H3,G0,G1,G2,G3⟩
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,k12⟩ := centre_kernel87
    (d:=y 0) (f:=y 1) (z:=y 2) (M:=y 3) (L:=y 4) (U:=y 5) (q:=y 6) (r:=y 7) (N:=y 8) (T:=y 9) (V:=y 10) (C:=y 11) (E:=y 12)
    (l:=l) nv na nw P0 P1 P2 P3 P4 H0 H1 H2 H3 G0 G1 G2 G3
  obtain ⟨i,piv⟩ := obs.2.2.2
  have h : y i = 0 := by
    fin_cases i
    · exact k0
    · exact k1
    · exact k2
    · exact k3
    · exact k4
    · exact k5
    · exact k6
    · exact k7
    · exact k8
    · exact k9
    · exact k10
    · exact k11
    · exact k12
  exact zero_ne_one (h.symm.trans piv)

end QSR.Integration.Ord.AxisField.Lower
