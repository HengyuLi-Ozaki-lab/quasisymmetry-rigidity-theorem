import CombineTc
import Final0z
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastTc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}
variable {r : Remaining}

open Bound0y

def Local (h : Ready u m) (r : Remaining) (O : ValuationSubring K) : Prop :=
  (OneTc m r ∧ ∃ w t, FreeTb h r O w t) ∨
  (TwoLabels m r ∧ ∃ w x t, Two h r O w x t) ∨
  (SevenLabels m r ∧ ∃ w x t, Seven h r O w x t)

theorem actual (rows : FieldRows h r) (td : Spectrum0x.Tangent h r) (co : ConstantsIn O)
    (out : k h∉O) (ix : X h∈O) (nt : torque h∉O) :
    r.p₂ 1=0 ∧ Local h r O := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨pr,w,x,t,v,nz,a⟩ := fast rows td co out ix nt
  refine ⟨pr,?_⟩
  rcases a with ⟨rfl,_,_⟩|⟨rel,e,f⟩|⟨rel,e,f⟩
  · obtain ⟨w,t,g,_⟩ := freeTb v nz
    exact .inl ⟨g.labels rows,w,t,g⟩
  · obtain ⟨p,rp,eq⟩ := Spectrum0x.scaled v.base v.rx v.rt (.inr (.inr (.inr rel)))
    have q : x=putConstant co (2/3)*w := by
      rw [map_div₀,map_ofNat,map_ofNat]
      linear_combination rel/3
    have nx : x≠0 := by rw [q];exact mul_ne_zero ((map_ne_zero _).mpr (by norm_num)) v.base.nw
    have c : (diff m r:ℂ)= -2 := by exact_mod_cast f
    have te : t^2=putConstant co (-1) := by rw [e,map_neg,map_one]
    obtain ⟨w,x,t,b⟩ := obtainSite v nz nx pr rp eq (by norm_num) q te c
    exact .inr (.inl ⟨(two_labels b rows).1,w,x,t,b⟩)
  · obtain ⟨p,rp,eq⟩ := Spectrum0x.scaled v.base v.rx v.rt (.inr (.inr (.inl rel)))
    have q : x=putConstant co (7/16)*w := by
      rw [map_div₀,map_ofNat,map_ofNat]
      linear_combination rel/16
    have nx : x≠0 := by rw [q];exact mul_ne_zero ((map_ne_zero _).mpr (by norm_num)) v.base.nw
    have c : (diff m r:ℂ)=59/64 := by rw [f];push_cast;rfl
    have te : t^2=putConstant co (1/32) := by rw [e,map_div₀,map_one,map_ofNat]
    obtain ⟨w,x,t,b⟩ := obtainSite v nz nx pr rp eq (by norm_num) q te c
    exact .inr (.inr ⟨(seven_labels b rows).1,w,x,t,b⟩)

theorem no_two (a : OneTc m r) (b : TwoLabels m r) : False := by
  have z := a.2.2.1
  unfold tcE at z
  rw [b.1,b.2.2.1] at z
  norm_num at z

theorem no_seven (a : OneTc m r) (b : SevenLabels m r) : False := by
  have z := a.2.2.1
  unfold tcE at z
  rw [b.1,b.2.2.1] at z
  norm_num at z

theorem no_pair (a : TwoLabels m r) (b : SevenLabels m r) : False := by
  linarith [a.1,b.1]

theorem no_static (a : Local h r O) (s : Static0z.Static m r) : False := by
  rcases a with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩
  · rcases s.2.2 with ⟨d,f,_⟩|⟨d,_⟩
    · have z := a.2.2.1
      unfold tcE tcF at z
      rw [d,f] at z
      linarith
    exact a.1.1 d
  · rcases s.2.2 with d|d <;> linarith [d.1,a.1]
  rcases s.2.2 with d|d <;> linarith [d.1,a.1]

def All (h : Ready u m) (r : Remaining) : Prop :=
  (OneTc m r ∧ ∀ O : ValuationSubring K, ConstantsIn O → k h∉O → ∃ w t, FreeTb h r O w t) ∨
  (TwoLabels m r ∧ ∀ O : ValuationSubring K, ConstantsIn O → k h∉O → ∃ w x t, Two h r O w x t) ∨
  (SevenLabels m r ∧ ∀ O : ValuationSubring K, ConstantsIn O → k h∉O → ∃ w x t, Seven h r O w x t)

theorem uniform (rows : FieldRows h r) (td : Spectrum0x.Tangent h r)
    (locked : Static0z.Restriction h r)
    (tan : ∀ O : ValuationSubring K, ConstantsIn O → k h∉O → X h∈O)
    (co : ConstantsIn O) (out : k h∉O) (nt : torque h∉O) :
    r.p₂ 1=0 ∧ All h r := by
  obtain ⟨q,b⟩ := actual rows td co out (tan O co out) nt
  have every (J : ValuationSubring K) (cj : ConstantsIn J) (z : k h∉J) : Local h r J :=
    (actual rows td cj z (tan J cj z)
      (fun it => no_static b (locked J cj z (tan J cj z) it))).2
  refine ⟨q,?_⟩
  rcases b with ⟨a,_⟩|⟨a,_⟩|⟨a,_⟩
  · refine .inl ⟨a,?_⟩
    intro J cj z
    rcases every J cj z with g|g|g
    · exact g.2
    · exact (no_two a g.1).elim
    exact (no_seven a g.1).elim
  · refine .inr (.inl ⟨a,?_⟩)
    intro J cj z
    rcases every J cj z with g|g|g
    · exact (no_two g.1 a).elim
    · exact g.2
    exact (no_pair a g.1).elim
  refine .inr (.inr ⟨a,?_⟩)
  intro J cj z
  rcases every J cj z with g|g|g
  · exact (no_seven g.1 a).elim
  · exact (no_pair g.1 a).elim
  exact g.2

end QSR.Integration.Ord.AxisField.Lower.FastTc
