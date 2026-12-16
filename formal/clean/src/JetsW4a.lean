import ScaleW4a
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {O : ValuationSubring K} {σ : ℕ → K} {s t x y e : K} {γ aa : ResidueField O}

def rhoW4a (σ : ℕ → K) := σ 2 * σ 10
def jetPW4a (σ : ℕ → K) := rhoW4a σ * (rhoW4a σ + σ 11)
def jetXW4a (σ : ℕ → K) := -(force140 σ + 6*rhoW4a σ*σ 11)
def jetVW4a (σ : ℕ → K) := force140 σ + rhoW4a σ*σ 11
def JetZeroW4a (O : ValuationSubring K) (σ : ℕ → K) : Prop :=
  Tiny134 O (σ 9 * σ 13) (coreP140.eval σ - σ 9 * σ 13 * jetPW4a σ)
def JetOneW4a (O : ValuationSubring K) (σ : ℕ → K) : Prop :=
  Tiny134 O (σ 9 * σ 13) (2*coreX140.eval σ - σ 9 * σ 13 * jetXW4a σ) ∧
  Tiny134 O (σ 9 * σ 13) (coreV140.eval σ - σ 9 * σ 13 * jetVW4a σ)

theorem divideW4a (c : Base139 O σ) (rg : Reduces O (force140 σ) γ) (ng : γ ≠ 0)
    (ry : Reduces O (y / σ 9) γ) (me : e ∈ O)
    (eq : Tiny134 O (monW4a.eval σ) (x*y-monW4a.eval σ*force140 σ*e)) :
    Tiny134 O (σ 9 * σ 13) (x-σ 9*σ 13*e) := by
  have t : Reduces O (force140 σ - y/σ 9) 0 := by
    simpa only [sub_self] using rg.sub ry
  apply Tiny134.cancel (y:=y/σ 9) _ ry ng
  unfold Tiny134 at *
  have a := eq.add (t.mul (Reduces.self (⟨e,me⟩ : O)))
  rw [zero_mul,add_zero,monW4a_eval] at a
  convert a using 1
  change _ = _ + (force140 σ - y/σ 9) * e
  field_simp [c.ng,c.nz]
  ring

theorem jetZeroW4a (co : ConstantsIn O) (c : Base139 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (ng : γ ≠ 0) (rg : Reduces O (force140 σ) γ)
    (m : FirstW4a O σ γ)
    (l : Tiny134 O (monW4a.eval σ) (faceL0W4a.eval σ))
    (y : Tiny134 O (monW4a.eval σ) (faceY0W4a.eval σ)) : JetZeroW4a O σ := by
  unfold faceL0W4a at l
  unfold faceY0W4a at y
  have hl := removeFaceW4a co ra na l
  have hy := removeFaceW4a co ra na y
  have ma : rhoW4a σ ∈ O := O.mul_mem _ _ (c.mem 2) (c.mem 10)
  have me : jetPW4a σ ∈ O := O.mul_mem _ _ ma (O.add_mem _ _ ma (c.mem 11))
  unfold JetZeroW4a
  apply divideW4a c rg ng m.1 me
  apply Tiny134.unit138 co 64 (by decide)
  have out := (hl.num 28).add (hy.num 12)
  rw [scaleM140,scaleN140] at out
  convert out using 1
  simp only [adsW4a,forceW4a,force140,jetPW4a,rhoW4a,Form65.eval]
  push_cast
  ring

theorem jetOneW4a (co : ConstantsIn O) (c : Base139 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (ng : γ ≠ 0) (rg : Reduces O (force140 σ) γ)
    (m : SecondW4a O σ γ)
    (l : Tiny134 O (monW4a.eval σ) (faceL1W4a.eval σ))
    (y : Tiny134 O (monW4a.eval σ) (faceY1W4a.eval σ)) : JetOneW4a O σ := by
  letI : CharZero (ResidueField O) := co.characteristic
  unfold faceL1W4a at l
  unfold faceY1W4a at y
  have hl := removeFaceW4a co ra na l
  have hy := removeFaceW4a co ra na y
  have ma : rhoW4a σ ∈ O := O.mul_mem _ _ (c.mem 2) (c.mem 10)
  have mx : jetXW4a σ ∈ O := O.neg_mem _ (O.add_mem _ _ (force_mem140 c)
    (O.mul_mem _ _ (O.mul_mem _ _ (show (6:K) ∈ O from natCast_mem O.toSubring 6) ma) (c.mem 11)))
  have mv : jetVW4a σ ∈ O := O.add_mem _ _ (force_mem140 c) (O.mul_mem _ _ ma (c.mem 11))
  have rp : Reduces O (2*coreP140.eval σ/σ 9) γ := by
    rw [mul_div_assoc]
    convert (coef136 co 2).mul m.2.2.2 using 1 <;> push_cast <;> ring
  constructor
  · apply divideW4a c rg ng rp mx
    apply Tiny134.unit138 co 16 (by decide)
    have out := (hl.num 28).add (hy.num 12)
    rw [scaleM140,scaleN140] at out
    convert out using 1
    simp only [adsWW4a,adsW4a,forceW4a,force140,jetXW4a,rhoW4a,Form65.eval]
    push_cast
    ring
  · apply divideW4a c rg ng rp mv
    apply Tiny134.unit138 co (-32) (by decide)
    have out := (hl.num 36).add (hy.num 16)
    rw [scaleM140,scaleN140] at out
    convert out using 1
    simp only [adsWW4a,adsW4a,forceW4a,force140,jetVW4a,rhoW4a,Form65.eval]
    push_cast
    ring

def JetsW4a (O : ValuationSubring K) (σ : ℕ → K) : Prop :=
  BoundW4a O σ (monW4a.eval σ) ∧ ObservedW4a O σ (monW4a.eval σ) ∧
  ∃ γ : ResidueField O, γ ≠ 0 ∧ Reduces O (force140 σ) γ ∧
    ((FirstW4a O σ γ ∧ JetZeroW4a O σ) ∨ (SecondW4a O σ γ ∧ JetOneW4a O σ))

theorem jetsW4a (co : ConstantsIn O) (c : Base139 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (marks : Marks141 O σ) (cor : Corrected141 O σ)
    (obs : ∀ {s}, BoundW4a O σ s → ObservedW4a O σ s) :
    JetsW4a O σ := by
  have b := scaleW4a co c ra na marks cor obs
  have o := obs b
  obtain ⟨γ,ng,rg,m⟩ := marks
  refine ⟨b,o,γ,ng,rg,?_⟩
  obtain ⟨_,_,l,y⟩ := o
  rcases m with m|m
  · obtain ⟨hl,hy⟩ := firstSignedW4a c b rg m l y
    exact .inl ⟨m,jetZeroW4a co c ra na ng rg m hl hy⟩
  · obtain ⟨hl,hy⟩ := secondSignedW4a co c b rg m l y
    exact .inr ⟨m,jetOneW4a co c ra na ng rg m hl hy⟩

end QSR.Integration.Ord.AxisField.Lower
