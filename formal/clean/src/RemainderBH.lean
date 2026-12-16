import JetBH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}


theorem unfoldJet (p : Form65) :
    ∃ r : Form65, ∀ v : ℕ → K,
      p.eval (fun j => (lane j).val v) = (expand p).val v + v 10^3*r.eval v := by
  induction p with
  | lit z =>
    refine ⟨.lit 0,fun v => ?_⟩
    change (z:K)=z+v 10*(0:ℤ)+v 10^2*(0:ℤ)+v 10^3*(0:ℤ)
    simp
  | atom j =>
    refine ⟨.lit 0,fun v => ?_⟩
    change (lane j).val v=(lane j).val v+v 10^3*(0:ℤ)
    simp
  | add p q hp hq =>
    obtain ⟨c,hc⟩ := hp
    obtain ⟨d,hd⟩ := hq
    refine ⟨.add c d,fun v => ?_⟩
    change p.eval _ + q.eval _ = ((expand p).plus (expand q)).val v+_
    rw [hc,hd]
    simp only [Triple.plus,Triple.val,add_evalHW1j]
    ring
  | mul p q hp hq =>
    obtain ⟨c,hc⟩ := hp
    obtain ⟨d,hd⟩ := hq
    let a := expand p
    let b := expand q
    let R := Form65.atom 10
    let ea := Form65.add a.e (.add (.mul R a.l) (.mul (powHW1j R 2) a.q))
    let eb := Form65.add b.e (.add (.mul R b.l) (.mul (powHW1j R 2) b.q))
    refine ⟨.add (.add (.mul a.l b.q) (.add (.mul a.q b.l) (.mul R (.mul a.q b.q))))
      (.add (.mul ea d) (.add (.mul eb c) (.mul (powHW1j R 3) (.mul c d)))),fun v => ?_⟩
    change p.eval _ * q.eval _ = (a.times b).val v+_
    rw [hc,hd]
    simp only [Triple.times,Triple.val,ea,eb,a,b,R,add_evalHW1j,mul_evalHW1j,
      powHW1j_eval,atom_evalHW1j]
    ring

theorem separate (p : Form65) (h : uniform p=true) (v : ℕ → K) :
    p.eval (inflate v) = v 10 ^ degree p * p.eval (fun j => (lane j).val v) := by
  induction p with
  | lit n => change (n:K)=v 10^0*n; rw [pow_zero,one_mul]
  | atom i => rfl
  | add p q a b =>
    obtain ⟨h,d⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp h
    have eq : degree p=degree q := of_decide_eq_true d
    change p.eval _ + q.eval _ = v 10^degree p*(p.eval _ + q.eval _)
    rw [a i,b j,eq,mul_add]
  | mul p q a b =>
    obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp h
    change p.eval _ * q.eval _ = v 10^(degree p+degree q)*(p.eval _ * q.eval _)
    rw [a i,b j,pow_add]
    ring

theorem Triple.isolate {t : Triple} {d : ℕ} (a : t.good d=true) :
    ∃ r : Form65, ∀ v : ℕ → K, v 0 ^ 2= -1 →
      t.pack.eval (inflate v) = v 10^(d+2)*(t.top.eval v+v 10*r.eval v) := by
  simp only [good,Bool.and_eq_true_iff,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨⟨i,j⟩,k⟩,e⟩,f⟩,g⟩,h⟩,l⟩ := a
  obtain ⟨p,b⟩ := unfoldJet t.e
  obtain ⟨q,c⟩ := unfoldJet t.l
  obtain ⟨r,z⟩ := unfoldJet t.q
  let R := Form65.atom 10
  refine ⟨.add p (.add (.add (expand t.l).q (.mul R q))
    (.add (expand t.q).l (.add (.mul R (expand t.q).q) (.mul (powHW1j R 2) r)))),?_⟩
  intro v sq
  have q0 := exact_eval sq h
  have q1 := exact_eval sq l
  rw [add_evalHW1j,add_eq_zero_iff_eq_neg] at q1
  rw [pack,add_evalHW1j,add_evalHW1j,separate _ i,separate _ j,separate _ k,b v,c v,z v]
  simp only [pack,top,add_evalHW1j,mul_evalHW1j,powHW1j_eval,R,atom_evalHW1j,
    separate _ i,separate _ j,separate _ k,e,f,g,b v,c v,z v,Triple.val,q0,q1,
    pow_add,pow_one]
  ring

theorem decompose {t : Triple} {s : Split} {d : ℕ} {p : Form65}
    (a : test p t s d 1=true) :
    check dblBB 9 0 (d+2) (subHW1j p t.pack)=true ∧
    ∃ r : Form65, ∀ v : ℕ → K, v 0 ^ 2= -1 →
      t.pack.eval (inflate v) = v 10^(d+2)*(s.product.eval v+v 10*r.eval v) := by
  obtain ⟨⟨h,j⟩,k⟩ := (by simpa only [test,Bool.and_eq_true_iff] using a :
    (check dblBB 9 0 (d+2) (subHW1j p t.pack)=true ∧ t.good d=true) ∧
      exactBF (subHW1j (.mul (.lit (1:ℕ)) t.top) s.product)=true)
  obtain ⟨r,u⟩ := Triple.isolate j
  refine ⟨h,r,fun v sq => ?_⟩
  have l := exact_eval sq k
  rw [subHW1j_eval,mul_evalHW1j,lit_evalHW1j,sub_eq_zero] at l
  norm_num only [Nat.cast_one,Int.cast_one,one_mul] at l
  rw [u _ sq,l]

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
