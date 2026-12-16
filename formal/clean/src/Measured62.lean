import Jets62
import Eliminate62
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h))

include p in
theorem measured_b62 (rows : FieldRows h r)
    {i t a b : ResidueField O}
    (g : Jets62 h r c (residue O c.V) t i a b)
    (fi : FirstRow (residue O c.e) 1 (residue O c.U) (residue O c.V) i)
    (se : SecondRow (residue O c.e) 1 (residue O c.U) (residue O c.V) i t 1 a)
    (ang : Angular61 (residue O c.e) 1 (residue O c.U) (residue O c.V) i t b) :
    KnownSix h c ∧ B62 (residue O c.e) 1 (residue O c.U) (residue O c.V) t ∧
      DB62 (residue O c.e) 1 (residue O c.U) (residue O c.V) t := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  obtain ⟨X,Y,hx,hy,x,y⟩ := step5_general h r p c rows g
  obtain ⟨Z,W,hz,hw,u,_⟩ := step6_general h r p c rows g hx hy
  have known : KnownSix h c := by
    intro n lo le
    interval_cases n
    · change ((δ (k h))⁻¹)^1*(c.e:K)^0*δ (k h) ∈ O ∧
        ((δ (k h))⁻¹)^1*(c.e:K)^0*δ (j h) ∈ O
      rw [pow_one,pow_zero,mul_one]
      exact ⟨as_member g.dk,as_member (p.small.mul p.rate)⟩
    · exact ⟨as_member g.k2,as_member g.j2⟩
    · exact ⟨as_member g.k3,as_member g.j3⟩
    · exact ⟨as_member g.k4,as_member g.j4⟩
    · exact ⟨as_member hx,as_member hy⟩
    · exact ⟨as_member hz,as_member hw⟩
  have hidden := hidden_band h r p c rows known
  obtain ⟨e0,e1⟩ := head_zero h r p c known (hidden.residue_zero p.small)
    (hidden.diff.residue_zero p.small)
  have lo := (level62_0 h r p c g.k3 g.j3 g.k4 g.j4 hx hy).unique e0
  have ul := (level62_1 h r p c g.k3 g.j3 g.k4 g.j4 hx hy hz hw).unique e1
  have nz : putConstant p.base (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  exact ⟨known,eliminate62 nz fi se ang x y u lo ul⟩

def At62 : Prop :=
  let z := residue O c.e
  let R := residue O c.U
  let v := residue O c.V
  let t := residue O d.T
  d.w = 1 ∧ R ≠ 0 ∧ KnownSix h c ∧
  G61 z 1 R v t ∧ B62 z 1 R v t ∧ DB62 z 1 R v t ∧
  ∃ i a b : ResidueField O,
    Jets62 h r c v t i a b ∧
    FirstRow z 1 R v i ∧ SecondRow z 1 R v i t 1 a ∧ Angular61 z 1 R v i t b ∧
    (z = 0 → v^2 = -4*R^2 ∧ t = 0 ∧ i = 0) ∧
    (z = 1 → DDB62 z 1 R v t → R = 1 ∧ v^2 = 8 ∧ t = -6*v ∧ i = -1)

include p in
theorem measured_at62 (rows : FieldRows h r) : At62 h r c d := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  obtain ⟨ew,gg,i,a,b,hi,ha,hb,fi,se,ang⟩ := field_general h r p c d rows
  have cu := nonzero_general h r p c rows
  have k3 : Reduces O (scaledJet h c.e d.w 3 (k h)) i := by
    rw [ew,show ((1:O):K) = (1:K) from rfl,jet_one]; exact hi
  have k4 : Reduces O (scaledJet h c.e d.w 4 (k h)) a := by
    rw [ew,show ((1:O):K) = (1:K) from rfl,jet_one]; exact ha
  have j4 : Reduces O (scaledJet h c.e d.w 4 (j h)) b := by
    rw [ew,show ((1:O):K) = (1:K) from rfl,jet_one]; exact hb
  have size := fourth_sized h r p c d k3 k4 j4
  rw [ew] at size
  obtain ⟨dk,rk,sj,t⟩ := first_rates h p c d
  rw [ew] at rk sj t
  simp only [show ((1:O):K) = (1:K) from rfl,jet_one] at rk sj t
  have g : Jets62 h r c (residue O c.V) (residue O d.T) i a b :=
    ⟨size,dk,rk,hi,ha,sj,t,hb⟩
  obtain ⟨kn,hb0,hb1⟩ := measured_b62 h r p c rows g fi se ang
  refine ⟨ew,cu,kn,gg,hb0,hb1,i,a,b,g,fi,se,ang,?_,?_⟩
  · intro e
    rw [e] at fi gg hb0 hb1
    exact infinity62 cu fi gg hb0 hb1
  · intro e last
    have all := (four_iff62 _ _ _ _ _).mpr ⟨gg,hb0,hb1,last⟩
    have uw : residue O d.w = 1 := by rw [ew,map_one]
    rw [← uw] at all fi
    rcases (general_case h c d fi all).2 with out|alt
    · exact out.2
    · exact (zero_ne_one (alt.1.symm.trans e)).elim


end QSR.Integration.Ord.AxisField.Fast
