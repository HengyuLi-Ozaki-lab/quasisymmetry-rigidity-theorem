import FacesW4a
import ObservedW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {s t : K} {γ aa : ResidueField O}

theorem monW4a_eval (σ : ℕ → K) : monW4a.eval σ = (σ 9)^2*σ 13 := by
  rw [pow_two]
  rfl

theorem removeFaceW4a (co : ConstantsIn O)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0) {m n : ℤ} {p : Form65}
    (e : Tiny134 O s ((onFaceW4a m n p).eval σ)) :
    Tiny134 O s ((m:K)*varM139.eval σ+((n:K)*varN139.eval σ+
      ((4:ℤ):K)*monW4a.eval σ*p.eval σ)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  exact Tiny134.cancel (y:=((432:ℤ):K)*σ 2) e
    ((coef136 co 432).mul ra) (mul_ne_zero (by norm_num) na)

theorem killW4a (co : ConstantsIn O) (c : Base139 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0) {f g : Form65}
    (l : Tiny134 O s ((onFaceW4a 16 12 f).eval σ))
    (y : Tiny134 O s ((onFaceW4a (-36) (-28) g).eval σ))
    (kill : Tiny134 O s (monW4a.eval σ)) :
    Tiny134 O s (varM139.eval σ) ∧ Tiny134 O s (varN139.eval σ) := by
  have aux (p : Form65) : Tiny134 O s (((4:ℤ):K)*monW4a.eval σ*p.eval σ) := by
    rw [mul_comm _ (p.eval σ)]
    exact (kill.num 4).mul (member131 c.mem p)
  have hl := (removeFaceW4a co ra na l).sub (aux f)
  have hy := (removeFaceW4a co ra na y).sub (aux g)
  rw [← add_assoc,add_sub_cancel_right] at hl hy
  constructor
  · apply Tiny134.unit138 co 16 (by decide)
    convert (hl.num 28).add (hy.num 12) using 1
    push_cast
    ring
  · apply Tiny134.unit138 co (-16) (by decide)
    convert (hl.num 36).add (hy.num 16) using 1
    push_cast
    ring

theorem scaleW4a (co : ConstantsIn O) (c : Base139 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (marks : Marks141 O σ) (cor : Corrected141 O σ)
    (obs : ∀ {s}, BoundW4a O σ s → ObservedW4a O σ s) :
    BoundW4a O σ (monW4a.eval σ) := by
  classical
  let T := monW4a.eval σ
  have nt : T ≠ 0 := by
    rw [show T=monW4a.eval σ from rfl,monW4a_eval]
    exact mul_ne_zero (pow_ne_zero 2 c.ng) c.nz
  let S : Finset K := {varM139.eval σ,varN139.eval σ,T}
  obtain ⟨s,ms,ns,dom⟩ := scale138 (O:=O) S ⟨T,by simp [S],nt⟩
  have hm := dom (varM139.eval σ) (by simp [S])
  have hn := dom (varN139.eval σ) (by simp [S])
  have ht := dom T (by simp [S])
  have b0 := bound140 c cor.1
  have b : BoundW4a O σ s := ⟨b0,cor,hm,hn,by rw [← monW4a_eval]; exact ht⟩
  have live : ¬ Tiny134 O s (monW4a.eval σ) := by
    intro tiny
    obtain ⟨_,_,el,ey⟩ := obs b
    obtain ⟨γ,_,rg,both⟩ := marks
    have kill : Tiny134 O s (varM139.eval σ) ∧ Tiny134 O s (varN139.eval σ) := by
      rcases both with m|m
      · obtain ⟨l,y⟩ := firstSignedW4a c b rg m el ey
        unfold faceL0W4a at l
        unfold faceY0W4a at y
        exact killW4a co c ra na l y tiny
      · obtain ⟨l,y⟩ := secondSignedW4a co c b rg m el ey
        unfold faceL1W4a at l
        unfold faceY1W4a at y
        exact killW4a co c ra na l y tiny
    have tt : Tiny134 O s s := by
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at ms
      rcases ms with e|e|e
      · rw [← e] at kill
        exact kill.1
      · rw [← e] at kill
        exact kill.2
      · change Tiny134 O s T at tiny
        rwa [← e] at tiny
    unfold Tiny134 at tt
    rw [div_self ns] at tt
    exact one_ne_zero ((Reduces.one O).unique tt)
  have tt : T/T ∈ O := by rw [div_self nt]; exact O.one_mem
  have q := move141 ht live tt
  have go {x : K} (h : x/s ∈ O) : x/T ∈ O := by
    have z := O.mul_mem _ _ h q
    rwa [div_mul_div_cancel₀ ns] at z
  exact ⟨b0,cor,go hm,go hn,by rw [← monW4a_eval]; exact tt⟩

end QSR.Integration.Ord.AxisField.Lower
