import Limit140
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {s t x y : K}

theorem limits140 (co : ConstantsIn O) (c : Base139 O σ) (ed : Edges139 O σ)
    (sq : ∀ s, Bound140 O σ s → Tiny134 O (s^2) (lead140.eval σ)) :
    Limits140 O σ := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨k,nk,b,live,_,_,ex,el⟩ := ed
  have nz : (4:K)*σ 13 ≠ 0 := mul_ne_zero (by norm_num) c.nz
  obtain ⟨s,ns,rfl⟩ : ∃ s : K, s≠0 ∧ k=4*σ 13*s :=
    ⟨k/(4*σ 13),div_ne_zero nk nz,(mul_div_cancel₀ _ nz).symm⟩
  have m := bound140 c b
  have q := sq s m
  unfold Tiny134 at live ex el q
  rw [scaleX140,scaleV140,← mul_add,mul_div_mul_left _ _ nz,add_div] at ex
  rw [force_eq140,mul_div_mul_left _ _ nz,sub_div,sub_div,mul_div_assoc,mul_div_assoc,
      ← div_mul_eq_mul_div] at el
  rw [product_eq140,add_div,pow_two,mul_div_assoc (64:K),mul_div_assoc (48:K),
    ← div_mul_div_comm,← div_mul_div_comm] at q
  simp only [scaleX140,scaleV140,scaleB140,scaleA140,mul_div_mul_left _ _ nz] at live
  have res (x : K) (hx : x ∈ O) : ∃ t : ResidueField O, Reduces O x t :=
    ⟨_,Reduces.self (⟨x,hx⟩ : O)⟩
  obtain ⟨x,rx⟩ := res _ m.hx
  obtain ⟨v,rv⟩ := res _ m.hv
  obtain ⟨a,ra⟩ := res _ m.ha
  obtain ⟨j,rj⟩ := res _ m.hb
  obtain ⟨p,rp⟩ := res _ m.hp
  obtain ⟨r,rr⟩ := res _ (force_mem140 c)
  have hp : p = -1*v-j := by
    apply rp.unique
    rw [scaleP140,sub_div,mul_div_assoc]
    exact (c.gv.mul rv).sub rj
  have hx := (rx.add rv).unique ex
  have hl : 3*x-2*j-a*r = 0 := by
    have k := ((((coef136 co 3).mul rx).sub ((coef136 co 2).mul rj)).sub (ra.mul rr))
    norm_num at k
    exact k.unique el
  have hq : 64*(p*x)+48*(p*v)=0 := by
    have k := ((coef136 co 64).mul (rp.mul rx)).add ((coef136 co 48).mul (rp.mul rv))
    norm_num at k
    exact k.unique q
  have ne : x≠0 ∨ v≠0 ∨ j≠0 ∨ a≠0 := by
    by_contra! bad
    obtain ⟨rfl,rfl,rfl,rfl⟩ := bad
    exact live.elim (· rx) (fun l => l.elim (· rv) (fun n => n.elim (· rj) (· ra)))
  obtain ⟨na,e⟩ := unit_case140 hp hx hl hq ne
  have adjust {Y : K} {y : ResidueField O} (ry : Reduces O (Y/s) y) :
      Reduces O (Y/σ 9) (y/a) := by
    have aux := ry.div ra na
    rw [div_div_div_comm,div_self ns,div_one] at aux
    exact aux
  have X := adjust rx
  have V := adjust rv
  have P := adjust rp
  refine ⟨as_member X,as_member V,as_member (adjust rj),as_member P,?_,?_,?_,?_⟩
  · unfold Tiny134
    rw [add_div]
    have tmp := X.add V
    rw [← add_div x v,hx,zero_div] at tmp
    exact tmp
  · have k := adjust (Y:=3*coreX140.eval σ-2*coreB140.eval σ-σ 9*force140 σ)
      (y:=0) (by
        rw [sub_div,sub_div,mul_div_assoc,mul_div_assoc,← div_mul_eq_mul_div]
        exact el)
    rwa [zero_div] at k
  · unfold Tiny134
    rw [pow_two,← div_mul_div_comm]
    have tmp := P.mul X
    rw [div_mul_div_comm p _ x,e,zero_div] at tmp
    exact tmp
  · rcases mul_eq_zero.mp e with eq|eq
    · left
      rwa [eq,zero_div] at P
    · right
      rwa [eq,zero_div] at X

end QSR.Integration.Ord.AxisField.Lower
