import Jets2uI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
namespace PackT

noncomputable def blockAI (m q : Data) : Data :=
  let n := m.p.height2o
  let t := 6+(m.d+q.d)
  let u : Data := ⟨q.ok && decide (n ≤ t), q.b,q.d,q.s, q.p.high2o (t-n)⟩
  m.mul u

noncomputable def computeAI (q : ℕ → Term55) : Plan2o → Data :=
  @Plan2o.rec (fun _ => Data)
   (fun i m => blockAI (runCode m) (runCode (q i))) (fun _ _ x y => x.plus y)

noncomputable def inspectPlanAI (q : ℕ → Term55) (p : Plan2o) (z : Term55) : Bool :=
  zeroCheck ((computeAI q p).plus (runCode z).neg)

theorem pairAI (a b : Plan2o) :
    computeAI equations2o (.join a b) =
    (computeAI equations2o a).plus (computeAI equations2o b) := rfl

theorem unitAI (i : ℕ) (m : Term55) :
    computeAI equations2o (.leaf i m) =
    blockAI (runCode m) (runCode (equations2o i)) := rfl
variable {O : ValuationSubring K} {e : K} {σ : ℕ → K}

def CertifiedAI (O : ValuationSubring K) (e : K) (σ : ℕ → K) (p : Data) : Prop :=
  p.ok=true → ∃ v : K, Correct σ v p ∧ e^6*v∈O

theorem Scaled2o.removeAI (h : Scaled2o O e σ) {v : K} {d s : ℕ} (ns : s≠0)
    (a : e^(6+d)*(v*(s:K)*basis σ^d)∈O) : e^6*v∈O := by
  have sn : (s:K)≠0 := Nat.cast_ne_zero.mpr ns
  have inv : (s:K)⁻¹∈O := by simpa only [map_inv₀,map_natCast] using h.co ((s:ℂ)⁻¹)
  have he := left_ne_zero_of_mul h.nz
  have hb := right_ne_zero_of_mul h.nz
  convert O.toSubring.mul_mem (O.toSubring.mul_mem a (O.pow_mem h.units d)) inv using 1
  rw [pow_add,mul_inv_rev,mul_pow,inv_pow,inv_pow]
  field_simp <;> ring

theorem Scaled2o.branchAI (h : Scaled2o O e σ) {m q : Data} {v : K}
    (a : Correct σ v m) (b : Correct σ 0 q) : CertifiedAI O e σ (blockAI m q) := by
  let n:=m.p.height2o
  let t:=6+(m.d+q.d)
  let u : Data := ⟨q.ok && decide (n ≤ t), q.b,q.d,q.s, q.p.high2o (t-n)⟩
  intro ok
  change (m.ok && (q.ok && decide (n ≤ t)) && decide (m.b+q.b<65536))=true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hm,hq,le⟩,_⟩:=ok
  obtain ⟨sm,_,em⟩:=a hm
  obtain ⟨sq,cq,eq⟩:=b hq
  rw [zero_mul,zero_mul] at eq
  let z:= u.p.meaning σ/ ((q.s:K)*basis σ^q.d)
  have nb:=right_ne_zero_of_mul h.nz
  have ez : u.p.meaning σ = z*(q.s:K)*basis σ^q.d := by
    rw [mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr sq) (pow_ne_zero _ nb))]
  have cz:Correct σ z u:=fun _=>⟨sq,Raw.high_cap2o cq _,ez⟩
  refine ⟨v*z,a.mul cz,?_⟩
  have hi:=h.cut q.p (t-n)
  rw [eq,zero_sub,mul_neg] at hi
  have hpos: e^(t-n)*u.p.meaning σ∈O := by simpa only [neg_neg] using O.toSubring.neg_mem hi
  have p:=O.toSubring.mul_mem (h.raw m.p n le_rfl) hpos
  rw [mul_mul_mul_comm,←pow_add,Nat.add_sub_of_le le,em,ez] at p
  apply h.removeAI (d:=m.d+q.d) (mul_ne_zero sm sq)
  rw [Nat.cast_mul,pow_add (basis σ)]
  change e^t*_ ∈ O
  convert p using 1
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable (h : Ready u m) (r : Remaining) (q : ℕ → Term55)

theorem soundAI (s : Scaled2o O e (symbolW0q h r)) (z : ∀ i, readW0q h r (q i) = 0)
    (p : Plan2o) : CertifiedAI O e (symbolW0q h r) (computeAI q p) := by
  induction p with
  | leaf i v =>
    have a := runCode_spec h r (q i)
    rw [z i] at a
    exact s.branchAI (runCode_spec h r v) a
  | join a b ia ib =>
    intro ok
    obtain ⟨ka,kb⟩:=plus_ok2o (a:=computeAI q a) (b:=computeAI q b) ok
    obtain ⟨x,cx,ex⟩:=ia ka
    obtain ⟨y,cy,ey⟩:=ib kb
    exact ⟨x+y,cx.plus cy, by rw [mul_add]; exact O.toSubring.add_mem ex ey⟩

theorem resultAI (s : Scaled2o O e (symbolW0q h r)) (z : ∀ i, readW0q h r (q i) = 0)
    (p : Plan2o) (v : Term55) (check : inspectPlanAI q p v = true) : e^6*readW0q h r v∈O := by
  have ok := (Bool.and_eq_true_iff.mp check).1
  obtain ⟨x,c,ex⟩ := soundAI h r q s z p (plus_ok2o ok).1
  have eq := zero_spec (c.plus (runCode_spec h r v).neg) (basis_ne h r) check
  rw [← sub_eq_add_neg,sub_eq_zero] at eq
  rwa [←eq]

end PackT
end QSR.Integration.Ord.AxisField.Lower

end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_0_AI : computeAI equations2o plan2o_0 = vP2p0 := by
  have q : runCode (equations2o 0) = CellsV.snap12912 := CellsV.valueF2V
  unfold plan2o_0
  simp only [pairAI,unitAI,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT

end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_1_AI : computeAI equations2o plan2o_1 = vP2p1 := by
  have q : runCode (equations2o 1) = CellsV.snap13215 := CellsV.valueR3V
  unfold plan2o_1
  simp only [pairAI,unitAI,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT

end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_2_AI : computeAI equations2o plan2o_2 = vP2p2 := by
  have q : runCode (equations2o 2) = dU2 := rootR2U
  unfold plan2o_2
  simp only [pairAI,unitAI,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT

end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_3_AI : computeAI equations2o plan2o_3 = vP2p3 := by
  have q : runCode (equations2o 3) = dU1 := rootR1U
  unfold plan2o_3
  simp only [pairAI,unitAI,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT

end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_4_AI : computeAI equations2o plan2o_4 = vP2p4 := by
  have q : runCode (equations2o 4) = dU0 := rootR0U
  unfold plan2o_4
  simp only [pairAI,unitAI,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT

end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_5_AI : computeAI equations2o plan2o_5 = vP2p5 := by
  have q : runCode (equations2o 5) = CellsV.snap13721 := CellsV.valueX1V
  unfold plan2o_5
  simp only [pairAI,unitAI,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT

end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_6_AI : computeAI equations2o plan2o_6 = vP2p6 := by
  have q : runCode (equations2o 6) = CellsV.snap13276 := CellsV.valueY0V
  unfold plan2o_6
  simp only [pairAI,unitAI,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT

end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_7_AI : computeAI equations2o plan2o_7 = vP2p7 := by
  have q : runCode (equations2o 7) = CellsV.snap13393 := CellsV.valueY1V
  unfold plan2o_7
  simp only [pairAI,unitAI,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT

end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem block_8_AI : computeAI equations2o plan2o_8 = vP2p8 := by
  have q : runCode (equations2o 8) = CellsV.snap13582 := CellsV.valueY2V
  unfold plan2o_8
  simp only [pairAI,unitAI,q]
  apply matchesU_spec
  decide +kernel
end QSR.Integration.Ord.AxisField.Lower.PackT

end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 90000000
set_option maxRecDepth 250000

theorem assembleAI
    (h0 : computeAI equations2o plan2o_0 = vP2p0)
    (h1 : computeAI equations2o plan2o_1 = vP2p1)
    (h2 : computeAI equations2o plan2o_2 = vP2p2)
    (h3 : computeAI equations2o plan2o_3 = vP2p3)
    (h4 : computeAI equations2o plan2o_4 = vP2p4)
    (h5 : computeAI equations2o plan2o_5 = vP2p5)
    (h6 : computeAI equations2o plan2o_6 = vP2p6)
    (h7 : computeAI equations2o plan2o_7 = vP2p7)
    (h8 : computeAI equations2o plan2o_8 = vP2p8)
    : inspectPlanAI equations2o total2o rhs2o = true := by
  unfold inspectPlanAI total2o
  simp only [pairAI,h0,h1,h2,h3,h4,h5,h6,h7,h8]
  exact total2p
theorem nineAI : inspectPlanAI equations2o total2o rhs2o = true :=
  assembleAI block_0_AI block_1_AI block_2_AI block_3_AI block_4_AI block_5_AI block_6_AI block_7_AI block_8_AI

end QSR.Integration.Ord.AxisField.Lower.PackT
