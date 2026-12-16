import EntryAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

variable {F : Type} [_root_.Field F]
theorem lit_evalBB (σ : ℕ → F) (n : ℤ) : (Form65.lit n).eval σ = (n:F) := rfl
theorem atom_evalBB (σ : ℕ → F) (j : ℕ) : (Form65.atom j).eval σ = σ j := rfl
theorem add_evalBB (σ : ℕ → F) (p q : Form65) :
    (Form65.add p q).eval σ = p.eval σ+q.eval σ := rfl
theorem mul_evalBB (σ : ℕ → F) (p q : Form65) :
    (Form65.mul p q).eval σ = p.eval σ*q.eval σ := rfl
theorem negHW1j_evalBB (σ : ℕ → F) (p : Form65) :
    (negHW1j p).eval σ = -(p.eval σ) := by
  change ((-1:ℤ):F) * p.eval σ = _
  rw [Int.cast_neg,Int.cast_one,neg_one_mul]
theorem subHW1j_evalBB (σ : ℕ → F) (p q : Form65) :
    (subHW1j p q).eval σ = p.eval σ-q.eval σ := by
  change p.eval σ + (negHW1j q).eval σ = _
  rw [negHW1j_evalBB,sub_eq_add_neg]
theorem powHW1j_evalBB (σ : ℕ → F) (p : Form65) (n : ℕ) :
    (powHW1j p n).eval σ = p.eval σ ^ n := by
  induction n with
  | zero =>
    change ((1:ℤ):F) = _
    rw [Int.cast_one,pow_zero]
  | succ n ih =>
    change (powHW1j p n).eval σ * p.eval σ = _
    rw [ih,pow_succ]

private theorem form_denBB (f : Form65) : f.code.d = 0 ∧ f.code.s = 1 := by
  induction f with
  | lit | atom => exact ⟨rfl,rfl⟩
  | add a b ha hb =>
    change max a.code.d b.code.d = 0 ∧ Nat.lcm a.code.s b.code.s = 1
    rw [ha.1,hb.1,ha.2,hb.2]
    exact ⟨rfl,rfl⟩
  | mul a b ha hb =>
    change a.code.d+b.code.d = 0 ∧ a.code.s*b.code.s = 1
    rw [ha.1,hb.1,ha.2,hb.2]
    exact ⟨rfl,rfl⟩

theorem form_codeBB (σ : ℕ → F) (f : Form65) :
    f.code.ok = true → f.code.p.meaning σ = f.eval σ := by
  intro ok
  obtain ⟨_,_,eq⟩ := Form65.code_spec σ f ok
  obtain ⟨d,s⟩ := form_denBB f
  rwa [s,d,Nat.cast_one,pow_zero,mul_one,mul_one] at eq


theorem exactBB {p : Form65} (test : zeroCheck p.code=true) (σ : ℕ → F) :
    p.eval σ = 0 := by
  obtain ⟨ok,empty⟩ := Bool.and_eq_true_iff.mp test
  have h : p.code.p = .nil := by
    cases h : p.code.p with
    | nil => rfl
    | node => rw [h] at empty; exact False.elim (Bool.false_ne_true empty)
  rw [← form_codeBB σ p ok,h]
  rfl

noncomputable def varsBB (x y z a : F) (j : ℕ) :=
  if j=0 then x else if j=1 then y else if j=2 then z else if j=3 then a else 0

theorem varsBB0 (x y z a : F) : varsBB x y z a 0=x := rfl
theorem varsBB1 (x y z a : F) : varsBB x y z a 1=y := rfl
theorem varsBB2 (x y z a : F) : varsBB x y z a 2=z := rfl
theorem varsBB3 (x y z a : F) : varsBB x y z a 3=a := rfl

noncomputable def initialB : Form65 :=
    (.add (.add (.add (.mul (.lit (2592)) (.mul (powHW1j (.atom 0) 3) (.atom 1)))
    (.mul (.lit (-7776)) (.mul (powHW1j (.atom 0) 2) (powHW1j (.atom 1) 2))))
    (.add (.mul (.lit (10368)) (.mul (powHW1j (.atom 0) 2) (.atom 2)))
    (.add (.mul (.lit (-20736)) (.mul (powHW1j (.atom 0) 2) (.atom 3)))
    (.mul (.lit (5184)) (.mul (.atom 0) (powHW1j (.atom 1) 3))))))
    (.add (.add (.mul (.mul (.lit (-31104)) (.atom 0)) (.mul (.atom 1) (.atom 2)))
    (.add (.mul (.mul (.lit (51840)) (.atom 0)) (.mul (.atom 1) (.atom 3)))
    (.mul (.lit (15552)) (.mul (powHW1j (.atom 1) 2) (.atom 2)))))
    (.add (.mul (.lit (-20736)) (.mul (powHW1j (.atom 1) 2) (.atom 3)))
    (.add (.mul (.lit (-38880)) (powHW1j (.atom 2) 2))
    (.mul (.lit (77760)) (.mul (.atom 2) (.atom 3)))))))

noncomputable def initialC : Form65 :=
    (.add (.add (.add (.add (.mul (.lit (1728)) (powHW1j (.atom 0) 6))
    (.add (.mul (.lit (5328)) (.mul (powHW1j (.atom 0) 5) (.atom 1)))
    (.mul (.lit (-39312)) (.mul (powHW1j (.atom 0) 4) (powHW1j (.atom 1) 2)))))
    (.add (.add (.mul (.lit (19584)) (.mul (powHW1j (.atom 0) 4) (.atom 2)))
    (.mul (.lit (-56448)) (.mul (powHW1j (.atom 0) 4) (.atom 3))))
    (.add (.mul (.lit (25344)) (.mul (powHW1j (.atom 0) 3) (powHW1j (.atom 1) 3)))
    (.mul (.mul (.lit (-168480)) (powHW1j (.atom 0) 3)) (.mul (.atom 1) (.atom 2))))))
    (.add (.add (.mul (.mul (.lit (282816)) (powHW1j (.atom 0) 3)) (.mul (.atom 1) (.atom 3)))
    (.add (.mul (.lit (65664)) (.mul (powHW1j (.atom 0) 2) (powHW1j (.atom 1) 4)))
    (.mul (.mul (.lit (222048)) (powHW1j (.atom 0) 2)) (.mul (powHW1j (.atom 1) 2) (.atom 2)))))
    (.add (.add (.mul (.mul (.lit (-310464)) (powHW1j (.atom 0) 2)) (.mul (powHW1j (.atom 1) 2) (.atom 3)))
    (.mul (.lit (-137808)) (.mul (powHW1j (.atom 0) 2) (powHW1j (.atom 2) 2))))
    (.add (.mul (.mul (.lit (247104)) (powHW1j (.atom 0) 2)) (.mul (.atom 2) (.atom 3)))
    (.mul (.lit (77760)) (.mul (powHW1j (.atom 0) 2) (powHW1j (.atom 3) 2)))))))
    (.add (.add (.add (.mul (.lit (-58752)) (.mul (.atom 0) (powHW1j (.atom 1) 5)))
    (.add (.mul (.mul (.lit (157248)) (.atom 0)) (.mul (powHW1j (.atom 1) 3) (.atom 2)))
    (.mul (.mul (.lit (-176256)) (.atom 0)) (.mul (powHW1j (.atom 1) 3) (.atom 3)))))
    (.add (.add (.mul (.mul (.lit (375840)) (.atom 0)) (.mul (.atom 1) (powHW1j (.atom 2) 2)))
    (.mul (.mul (.lit (-608256)) (.atom 0)) (.mul (.atom 1) (.mul (.atom 2) (.atom 3)))))
    (.add (.mul (.mul (.lit (-86400)) (.atom 0)) (.mul (.atom 1) (powHW1j (.atom 3) 2)))
    (.mul (.lit (-176256)) (.mul (powHW1j (.atom 1) 4) (.atom 2))))))
    (.add (.add (.add (.mul (.lit (235008)) (.mul (powHW1j (.atom 1) 4) (.atom 3)))
    (.mul (.lit (57024)) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 2) 2))))
    (.add (.mul (.mul (.lit (3456)) (powHW1j (.atom 1) 2)) (.mul (.atom 2) (.atom 3)))
    (.mul (.lit (-103680)) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 3) 2)))))
    (.add (.add (.mul (.lit (127008)) (powHW1j (.atom 2) 3))
    (.mul (.lit (259200)) (.mul (powHW1j (.atom 2) 2) (.atom 3))))
    (.add (.mul (.lit (-1254528)) (.mul (.atom 2) (powHW1j (.atom 3) 2)))
    (.mul (.lit (539136)) (powHW1j (.atom 3) 3)))))))

noncomputable def initialF : Form65 :=
    (.add (.add (.add (.add (.add (.mul (.lit (-8208)) (powHW1j (.atom 0) 7))
    (.mul (.lit (-69696)) (.mul (powHW1j (.atom 0) 6) (.atom 1))))
    (.add (.mul (.lit (327888)) (.mul (powHW1j (.atom 0) 5) (powHW1j (.atom 1) 2)))
    (.mul (.lit (-245952)) (.mul (powHW1j (.atom 0) 5) (.atom 2)))))
    (.add (.add (.mul (.lit (516960)) (.mul (powHW1j (.atom 0) 5) (.atom 3)))
    (.mul (.lit (-201600)) (.mul (powHW1j (.atom 0) 4) (powHW1j (.atom 1) 3))))
    (.add (.mul (.mul (.lit (1509408)) (powHW1j (.atom 0) 4)) (.mul (.atom 1) (.atom 2)))
    (.add (.mul (.mul (.lit (-2210400)) (powHW1j (.atom 0) 4)) (.mul (.atom 1) (.atom 3)))
    (.mul (.lit (-155520)) (.mul (powHW1j (.atom 0) 3) (powHW1j (.atom 1) 4)))))))
    (.add (.add (.add (.mul (.mul (.lit (-1262304)) (powHW1j (.atom 0) 3)) (.mul (powHW1j (.atom 1) 2) (.atom 2)))
    (.mul (.mul (.lit (1312704)) (powHW1j (.atom 0) 3)) (.mul (powHW1j (.atom 1) 2) (.atom 3))))
    (.add (.mul (.lit (1441584)) (.mul (powHW1j (.atom 0) 3) (powHW1j (.atom 2) 2)))
    (.add (.mul (.mul (.lit (-1935360)) (powHW1j (.atom 0) 3)) (.mul (.atom 2) (.atom 3)))
    (.mul (.lit (-1315008)) (.mul (powHW1j (.atom 0) 3) (powHW1j (.atom 3) 2))))))
    (.add (.add (.mul (.lit (-362880)) (.mul (powHW1j (.atom 0) 2) (powHW1j (.atom 1) 5)))
    (.mul (.mul (.lit (-1638144)) (powHW1j (.atom 0) 2)) (.mul (powHW1j (.atom 1) 3) (.atom 2))))
    (.add (.mul (.mul (.lit (2536704)) (powHW1j (.atom 0) 2)) (.mul (powHW1j (.atom 1) 3) (.atom 3)))
    (.add (.mul (.mul (.lit (-2433888)) (powHW1j (.atom 0) 2)) (.mul (.atom 1) (powHW1j (.atom 2) 2)))
    (.mul (.mul (.lit (765504)) (powHW1j (.atom 0) 2)) (.mul (.atom 1) (.mul (.atom 2) (.atom 3)))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit (5405184)) (powHW1j (.atom 0) 2)) (.mul (.atom 1) (powHW1j (.atom 3) 2)))
    (.mul (.lit (470016)) (.mul (.atom 0) (powHW1j (.atom 1) 6))))
    (.add (.mul (.mul (.lit (-456192)) (.atom 0)) (.mul (powHW1j (.atom 1) 4) (.atom 2)))
    (.add (.mul (.mul (.lit (27648)) (.atom 0)) (.mul (powHW1j (.atom 1) 4) (.atom 3)))
    (.mul (.mul (.lit (-3561408)) (.atom 0)) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 2) 2))))))
    (.add (.add (.mul (.mul (.lit (10312704)) (.atom 0)) (.mul (powHW1j (.atom 1) 2) (.mul (.atom 2) (.atom 3))))
    (.mul (.mul (.lit (-7796736)) (.atom 0)) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 3) 2))))
    (.add (.mul (.lit (-1350432)) (.mul (.atom 0) (powHW1j (.atom 2) 3)))
    (.add (.mul (.mul (.lit (-3032640)) (.atom 0)) (.mul (powHW1j (.atom 2) 2) (.atom 3)))
    (.mul (.mul (.lit (12348288)) (.atom 0)) (.mul (.atom 2) (powHW1j (.atom 3) 2)))))))
    (.add (.add (.add (.mul (.lit (-3960576)) (.mul (.atom 0) (powHW1j (.atom 3) 3)))
    (.mul (.lit (1410048)) (.mul (powHW1j (.atom 1) 5) (.atom 2))))
    (.add (.mul (.lit (-1880064)) (.mul (powHW1j (.atom 1) 5) (.atom 3)))
    (.add (.mul (.lit (487296)) (.mul (powHW1j (.atom 1) 3) (powHW1j (.atom 2) 2)))
    (.mul (.mul (.lit (-3483648)) (powHW1j (.atom 1) 3)) (.mul (.atom 2) (.atom 3))))))
    (.add (.add (.mul (.lit (3760128)) (.mul (powHW1j (.atom 1) 3) (powHW1j (.atom 3) 2)))
    (.mul (.lit (-2130624)) (.mul (.atom 1) (powHW1j (.atom 2) 3))))
    (.add (.mul (.mul (.lit (9735552)) (.atom 1)) (.mul (powHW1j (.atom 2) 2) (.atom 3)))
    (.add (.mul (.mul (.lit (-11632896)) (.atom 1)) (.mul (.atom 2) (powHW1j (.atom 3) 2)))
    (.mul (.lit (995328)) (.mul (.atom 1) (powHW1j (.atom 3) 3)))))))))

noncomputable def initialE : Form65 :=
    (.add (.add (.add (.add (.add (.mul (.lit (164736)) (powHW1j (.atom 0) 8))
    (.add (.mul (.lit (3128448)) (.mul (powHW1j (.atom 0) 7) (.atom 1)))
    (.mul (.lit (-11678976)) (.mul (powHW1j (.atom 0) 6) (powHW1j (.atom 1) 2)))))
    (.add (.mul (.lit (11453952)) (.mul (powHW1j (.atom 0) 6) (.atom 2)))
    (.add (.mul (.lit (-20090112)) (.mul (powHW1j (.atom 0) 6) (.atom 3)))
    (.mul (.lit (4998912)) (.mul (powHW1j (.atom 0) 5) (powHW1j (.atom 1) 3))))))
    (.add (.add (.mul (.mul (.lit (-54209664)) (powHW1j (.atom 0) 5)) (.mul (.atom 1) (.atom 2)))
    (.add (.mul (.mul (.lit (69923328)) (powHW1j (.atom 0) 5)) (.mul (.atom 1) (.atom 3)))
    (.mul (.lit (6253056)) (.mul (powHW1j (.atom 0) 4) (powHW1j (.atom 1) 4)))))
    (.add (.add (.mul (.mul (.lit (12085632)) (powHW1j (.atom 0) 4)) (.mul (powHW1j (.atom 1) 2) (.atom 2)))
    (.mul (.mul (.lit (9954048)) (powHW1j (.atom 0) 4)) (.mul (powHW1j (.atom 1) 2) (.atom 3))))
    (.add (.mul (.lit (-52951680)) (.mul (powHW1j (.atom 0) 4) (powHW1j (.atom 2) 2)))
    (.mul (.mul (.lit (39315456)) (powHW1j (.atom 0) 4)) (.mul (.atom 2) (.atom 3)))))))
    (.add (.add (.add (.mul (.lit (83990016)) (.mul (powHW1j (.atom 0) 4) (powHW1j (.atom 3) 2)))
    (.add (.mul (.lit (4202496)) (.mul (powHW1j (.atom 0) 3) (powHW1j (.atom 1) 5)))
    (.mul (.mul (.lit (88169472)) (powHW1j (.atom 0) 3)) (.mul (powHW1j (.atom 1) 3) (.atom 2)))))
    (.add (.add (.mul (.mul (.lit (-136912896)) (powHW1j (.atom 0) 3)) (.mul (powHW1j (.atom 1) 3) (.atom 3)))
    (.mul (.mul (.lit (2032128)) (powHW1j (.atom 0) 3)) (.mul (.atom 1) (powHW1j (.atom 2) 2))))
    (.add (.mul (.mul (.lit (264642048)) (powHW1j (.atom 0) 3)) (.mul (.atom 1) (.mul (.atom 2) (.atom 3))))
    (.mul (.mul (.lit (-412517376)) (powHW1j (.atom 0) 3)) (.mul (.atom 1) (powHW1j (.atom 3) 2))))))
    (.add (.add (.mul (.lit (12672000)) (.mul (powHW1j (.atom 0) 2) (powHW1j (.atom 1) 6)))
    (.add (.mul (.mul (.lit (35347968)) (powHW1j (.atom 0) 2)) (.mul (powHW1j (.atom 1) 4) (.atom 2)))
    (.mul (.mul (.lit (-28873728)) (powHW1j (.atom 0) 2)) (.mul (powHW1j (.atom 1) 4) (.atom 3)))))
    (.add (.add (.mul (.mul (.lit (292660992)) (powHW1j (.atom 0) 2)) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 2) 2)))
    (.mul (.mul (.lit (-814639104)) (powHW1j (.atom 0) 2)) (.mul (powHW1j (.atom 1) 2) (.mul (.atom 2) (.atom 3)))))
    (.add (.mul (.mul (.lit (566240256)) (powHW1j (.atom 0) 2)) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 3) 2)))
    (.mul (.lit (1717632)) (.mul (powHW1j (.atom 0) 2) (powHW1j (.atom 2) 3))))))))
    (.add (.add (.add (.add (.mul (.mul (.lit (292937472)) (powHW1j (.atom 0) 2)) (.mul (powHW1j (.atom 2) 2) (.atom 3)))
    (.add (.mul (.mul (.lit (-591432192)) (powHW1j (.atom 0) 2)) (.mul (.atom 2) (powHW1j (.atom 3) 2)))
    (.mul (.lit (127540224)) (.mul (powHW1j (.atom 0) 2) (powHW1j (.atom 3) 3)))))
    (.add (.mul (.lit (-19740672)) (.mul (.atom 0) (powHW1j (.atom 1) 7)))
    (.add (.mul (.mul (.lit (5750784)) (.atom 0)) (.mul (powHW1j (.atom 1) 5) (.atom 2)))
    (.mul (.mul (.lit (10395648)) (.atom 0)) (.mul (powHW1j (.atom 1) 5) (.atom 3))))))
    (.add (.add (.mul (.mul (.lit (54452736)) (.atom 0)) (.mul (powHW1j (.atom 1) 3) (powHW1j (.atom 2) 2)))
    (.add (.mul (.mul (.lit (-43296768)) (.atom 0)) (.mul (powHW1j (.atom 1) 3) (.mul (.atom 2) (.atom 3))))
    (.mul (.mul (.lit (-40089600)) (.atom 0)) (.mul (powHW1j (.atom 1) 3) (powHW1j (.atom 3) 2)))))
    (.add (.add (.mul (.mul (.lit (305752320)) (.atom 0)) (.mul (.atom 1) (powHW1j (.atom 2) 3)))
    (.mul (.mul (.lit (-1075078656)) (.atom 0)) (.mul (.atom 1) (.mul (powHW1j (.atom 2) 2) (.atom 3)))))
    (.add (.mul (.mul (.lit (990710784)) (.atom 0)) (.mul (.atom 1) (.mul (.atom 2) (powHW1j (.atom 3) 2))))
    (.mul (.mul (.lit (-39204864)) (.atom 0)) (.mul (.atom 1) (powHW1j (.atom 3) 3)))))))
    (.add (.add (.add (.mul (.lit (-59222016)) (.mul (powHW1j (.atom 1) 6) (.atom 2)))
    (.add (.mul (.lit (78962688)) (.mul (powHW1j (.atom 1) 6) (.atom 3)))
    (.mul (.lit (-37573632)) (.mul (powHW1j (.atom 1) 4) (powHW1j (.atom 2) 2)))))
    (.add (.add (.mul (.mul (.lit (172965888)) (powHW1j (.atom 1) 4)) (.mul (.atom 2) (.atom 3)))
    (.mul (.lit (-163049472)) (.mul (powHW1j (.atom 1) 4) (powHW1j (.atom 3) 2))))
    (.add (.mul (.lit (36288000)) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 2) 3)))
    (.mul (.mul (.lit (-75119616)) (powHW1j (.atom 1) 2)) (.mul (powHW1j (.atom 2) 2) (.atom 3))))))
    (.add (.add (.mul (.mul (.lit (24330240)) (powHW1j (.atom 1) 2)) (.mul (.atom 2) (powHW1j (.atom 3) 2)))
    (.add (.mul (.lit (-11280384)) (.mul (powHW1j (.atom 1) 2) (powHW1j (.atom 3) 3)))
    (.mul (.lit (76557312)) (powHW1j (.atom 2) 4))))
    (.add (.add (.mul (.lit (-109154304)) (.mul (powHW1j (.atom 2) 3) (.atom 3)))
    (.mul (.lit (-166219776)) (.mul (powHW1j (.atom 2) 2) (powHW1j (.atom 3) 2))))
    (.add (.mul (.lit (200060928)) (.mul (.atom 2) (powHW1j (.atom 3) 3)))
    (.mul (.lit (-43130880)) (powHW1j (.atom 3) 4))))))))


structure LocusBB (x y z a : F) : Prop where
  r4 : initialB.eval (varsBB x y z a)=0
  r6 : initialC.eval (varsBB x y z a)=0
  r7 : initialF.eval (varsBB x y z a)=0
  r8 : initialE.eval (varsBB x y z a)=0

end QSR.Integration.Ord.AxisField.Lower.OriginAS
