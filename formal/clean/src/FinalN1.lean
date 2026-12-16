import RealN1
import DefectsN1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

theorem ratesN1 (r : Remaining) (rows : FieldRows h r)
    (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0) (nu : U h≠0) :
    RatesW1m O (xkW1m h) (ykW1m h) (zkW1m h) (U h)⁻¹ := by
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  intro n l _ hx hy
  cases n with
  | zero => omega
  | succ d =>
    have gx := hx.grade (d:=d) (i:=1) le_rfl le_rfl
    have gy := hy.grade (d:=d) (i:=1) le_rfl le_rfl
    obtain ⟨_,_,gv,pp,gg,_⟩ := realN1 r rows base st nu gx gy
    obtain ⟨a,b⟩ := estimateN1 co gx gy gv pp gg
    exact ⟨a.cap le_rfl le_rfl,b.cap le_rfl le_rfl⟩

theorem leadN1 (r : Remaining) (rows : FieldRows h r)
    (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0) (nu : U h≠0) :
    LeadW1m O (xkW1m h) (ykW1m h) (zkW1m h) (W h) (U h)⁻¹ := by
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  intro hx hy ex ey
  have gx := hx.grade (d:=5) (i:=1) (by decide) le_rfl
  have gy := hy.grade (d:=5) (i:=1) (by decide) le_rfl
  have gr := ex.grade (d:=5) (i:=2) (by decide) (by decide)
  have gs := ey.grade (d:=5) (i:=2) (by decide) (by decide)
  obtain ⟨gz,gw,gv,_,_,hh⟩ := realN1 r rows base st nu gx gy
  have z := expandHN1 gx gy gz gw gv gr gs (funXn1 ..) (funYn1 ..)
  rw [add_sub_cancel_right] at z
  have a := z.sub hh
  rw [add_sub_cancel_left] at a
  have b := GradeN1.strip co 96 (by decide) a
  have f := b.cap (n:=7) (s:=6) (by decide) (by decide)
  exact ⟨f 0,f 1,f 2⟩

theorem integralN1 (r : Remaining) (rows : FieldRows h r)
    (prev : EndsW1j h) (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0) :
    U h ∈ O := by
  have nz (bad : U h∉O) : U h≠0 := by intro e;rw [e] at bad;exact bad O.zero_mem
  exact integralW1m prev (endW1m (testW1l (endsW1k r rows prev))) base st
    (fun bad => ratesN1 r rows base st (nz bad)) (fun bad => leadN1 r rows base st (nz bad))

def EndsW1n (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (k h)⁻¹ 0 →
    U h∈O ∧ X h/k h∈O ∧
    ((X h∈O ∧ ¬Reduces O (δ (W h)) 0) ∨
     (X h∉O ∧ Reduces O (U h) 0 ∧ inc (torsion h)/k h∈O ∧
      ∃ d t, Reduces O (X h/k h) d ∧ Reduces O (inc (torsion h)/k h) t ∧
        1+4*t^2+4*d^2=0 ∧ (t=0 ↔ d^2 = -(1/4))))

theorem endsW1n (r : Remaining) (rows : FieldRows h r) (prev : EndsW1j h) : EndsW1n h := by
  intro O base st
  have ok := integralN1 r rows prev base st
  refine ⟨ok,?_⟩
  rcases prev O base st with a|a|a
  · refine ⟨?_,Or.inl a.2⟩
    rw [div_eq_mul_inv]
    exact O.toSubring.mul_mem a.2.1 (as_member st)
  · exact False.elim (a.1 ok)
  · exact ⟨a.2.2.1,.inr ⟨a.1,a.2.1,a.2.2.2⟩⟩

end QSR.Integration.Ord.AxisField.Lower
