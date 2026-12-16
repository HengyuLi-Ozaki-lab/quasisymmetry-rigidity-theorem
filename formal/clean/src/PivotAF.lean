import FinalAE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LastAF
open FaceZ





open EqualAD
variable {x y z v ρ σ : K}

theorem compare (O : ValuationSubring K) (nx : x ≠ 0) (y : K) :
    ∃ ρ : K, (ρ=x ∨ ρ=y) ∧ ρ≠0 ∧ x/ρ∈O ∧ y/ρ∈O := by
  by_cases t : y/x ∈ O
  · exact ⟨x,Or.inl rfl,nx,by rw [div_self nx];exact O.one_mem,t⟩
  have ny : y≠0 := by
    rintro rfl
    exact t (by rw [zero_div];exact O.zero_mem)
  have q := (O.mem_or_inv_mem _).resolve_left t
  rw [inv_div] at q
  exact ⟨y,Or.inr rfl,ny,q,by rw [div_self ny];exact O.one_mem⟩

theorem transRatio (m : x/y∈O) (n : y/z∈O) (ny : y≠0) : x/z∈O := by
  rw [←div_mul_div_cancel₀ ny]
  exact O.toSubring.mul_mem m n

theorem choose (O : ValuationSubring K) (nv : v ≠ 0) (x y z : K) :
    ∃ ρ : K, ρ≠0 ∧ (ρ=v ∨ ρ=x ∨ ρ=y ∨ ρ=z) ∧ x/ρ∈O ∧ y/ρ∈O ∧ z/ρ∈O ∧ v/ρ∈O := by
  obtain ⟨u,eu,nu,mv,mx⟩ := compare O nv x
  obtain ⟨t,et,nt,mu,my⟩ := compare O nu y
  obtain ⟨ρ,e,n,mt,mz⟩ := compare O nt z
  refine ⟨ρ,n,?_,transRatio (transRatio mx mu nu) mt nt,transRatio my mt nt,mz,
    transRatio (transRatio mv mu nu) mt nt⟩
  rcases e with rfl|rfl
  · rcases et with rfl|rfl
    · exact eu.imp_right Or.inl
    · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

structure Pivot (O : ValuationSubring K) (h : Ready u m)
    (x y z v ρ : K) (A B C L ν : ResidueField O) : Prop where
  nz : ρ≠0
  mm : ρ∈intrinsic h
  sm : Reduces O ρ 0
  dx : Reduces O (x/ρ) A
  dy : Reduces O (y/ρ) B
  dz : Reduces O (z/ρ) C
  dv : Reduces O (v/ρ) L
  dn : Reduces O (δ ρ/ρ) ν
  nonzero : A=0 → B=0 → C=0 → L=0 → False

theorem obtainPivot (g : TangentT1 h O) (nv : v≠0)
    (mx : x∈intrinsic h) (my : y∈intrinsic h) (mz : z∈intrinsic h) (mv : v∈intrinsic h)
    (sx : Reduces O x 0) (sy : Reduces O y 0) (sz : Reduces O z 0) (sv : Reduces O v 0) :
    ∃ ρ : K, ∃ A B C L ν, Pivot O h x y z v ρ A B C L ν := by
  obtain ⟨ρ,n,e,a,b,c,l⟩ := choose O nv x y z
  obtain ⟨A,pa⟩ := datum _ a
  obtain ⟨B,pb⟩ := datum _ b
  obtain ⟨C,pc⟩ := datum _ c
  obtain ⟨L,pl⟩ := datum _ l
  have kind : ρ∈intrinsic h ∧ Reduces O ρ 0 := by
    rcases e with rfl|rfl|rfl|rfl
    · exact ⟨mv,sv⟩
    · exact ⟨mx,sx⟩
    · exact ⟨my,sy⟩
    · exact ⟨mz,sz⟩
  have reg : δ ρ/ρ∈O := by simpa only [one_mul] using g.2.2.1 _ kind.1
  obtain ⟨ν,pν⟩ := datum _ reg
  refine ⟨ρ,A,B,C,L,ν,n,kind.1,kind.2,pa,pb,pc,pl,pν,?_⟩
  intro ha hb hc hl
  have bad : Reduces O (ρ/ρ) 0 := by
    rw [ha] at pa
    rw [hb] at pb
    rw [hc] at pc
    rw [hl] at pl
    rcases e with rfl|rfl|rfl|rfl
    · exact pl
    · exact pa
    · exact pb
    · exact pc
  rw [div_self n] at bad
  exact zero_ne_one (bad.unique (Reduces.one O))

variable {T ζ ν : ResidueField O}

theorem diffQuotient (n : ρ ≠ 0) :
    δ (x/ρ) = δ x/ρ-δ ρ/ρ*(x/ρ) := by
  rw [div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_inv,smul_eq_mul]
  field_simp
  <;> ring

theorem paired (n : ρ≠0) (mx : x∈intrinsic h) (mr : ρ∈intrinsic h)
    (rd : Reduces O (δ ρ/ρ) ν) (rx : Reduces O (x/ρ) T) (dx : Reduces O (δ x/ρ) ζ) :
    DiffPair68 (intrinsic h) δ O T (ζ-ν*T) := by
  refine ⟨x/ρ,div_mem mx mr,rx,?_⟩
  rw [diffQuotient n]
  exact dx.sub (rd.mul rx)

theorem bounded (g : TangentT1 h O) (n : ρ≠0) (mx : x∈intrinsic h)
    (mr : ρ∈intrinsic h) (rd : Reduces O (δ ρ/ρ) ν) (rx : Reduces O (x/ρ) T) :
    ∃ d, Reduces O (δ x/ρ) d ∧ DiffPair68 (intrinsic h) δ O T (d-ν*T) := by
  have md : δ (x/ρ)∈O := (g.2.2.2 _ (div_mem mx mr) 1).1 (as_member rx)
  obtain ⟨u,du⟩ := datum _ md
  have p := du.add (rd.mul rx)
  rw [diffQuotient n,sub_add_cancel] at p
  exact ⟨_,p,paired n mx mr rd rx p⟩

end LastAF
end QSR.Integration.Ord.AxisField.Lower
