import ArcGBE
import ArcBBE
import ArcCBE
import ArcKBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE

open CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R S T : K} {σ : ℕ → K}

structure Obstruction (O : ValuationSubring K) (σ : ℕ → K) : Prop where
  g : Reduces O (obG.eval σ) 0
  b : Reduces O (obB.eval σ) 0
  c : Reduces O (obC.eval σ) 0
  k : Reduces O (obK.eval σ) 0

noncomputable def cof (p q r s : Form65) : Form65 :=
  .add (.add (.add (.mul obG p) (.mul obB q)) (.mul obC r)) (.mul obK s)

theorem Obstruction.eliminate (h : Obstruction O σ) (m : ∀j, σ j∈O)
    (sq : σ 0^2= -1) (j : ℕ) (p q r s d : Form65)
    (ok : identityCheck (subHW1j (cof p q r s) (.mul d (.atom j)))=true)
    {D : ResidueField O} (rD : Reduces O (d.eval σ) D) (nD : D≠0) :
    Reduces O (σ j) 0 := by
  have f := identityTrue sq ok
  rw [subHW1j_eval,sub_eq_zero,cof,mul_evalHW1j,atom_evalHW1j,add_evalHW1j,
    add_evalHW1j,add_evalHW1j,mul_evalHW1j,mul_evalHW1j,mul_evalHW1j,mul_evalHW1j] at f
  have u := (((smulW1f h.g (member131 m p)).add (smulW1f h.b (member131 m q))).add
    (smulW1f h.c (member131 m r))).add (smulW1f h.k (member131 m s))
  rw [f,zero_add,zero_add,zero_add] at u
  have t : Reduces O (σ j) _ := Reduces.self (⟨σ j,m j⟩ : O)
  rwa [(mul_eq_zero.mp ((rD.mul t).unique u)).resolve_left nD] at t

noncomputable def diagonal (n j k : ℕ) : Form65 :=
  .mul (.mul (.lit n) (.atom 1)) (.mul (powHW1j (.atom 2) j) (powHW1j (.atom 14) k))

theorem Obstruction.diag (h : Obstruction O σ) (m : ∀j, σ j∈O)
    (sq : σ 0^2= -1) (co : ConstantsIn O)
    {w a t : ResidueField O} (rw : Reduces O (σ 1) w)
    (ra : Reduces O (σ 2) a) (rt : Reduces O (σ 14) t)
    (nw : w≠0) (na : a≠0) (nt : t≠0)
    (n l k j : ℕ) (hn : n≠0) (p q r s : Form65)
    (ok : identityCheck (subHW1j (cof p q r s) (.mul (diagonal n l k) (.atom j)))=true) :
    Reduces O (σ j) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  refine h.eliminate m sq j p q r s _ ok (D:=((n : ResidueField O)*w)*(a^l*t^k)) ?_
    (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn) nw)
      (mul_ne_zero (pow_ne_zero _ na) (pow_ne_zero _ nt)))
  simp only [diagonal,mul_evalHW1j,atom_evalHW1j,powHW1j_eval,lit_evalHW1j,Int.cast_natCast]
  exact ((CubicI.num O n).mul rw).mul ((ra.pow l).mul (rt.pow k))

noncomputable def adjG9 : Form65 :=
    (.mul (powHW1j (.atom 2) 6) (.mul (powHW1j (.atom 14) 3) (.add (.mul (.atom 2) (.add (.mul (.lit (-19062521856)) (.atom 5))
    (.add (.mul (.lit (76250087424)) (.atom 4))
    (.mul (.lit (99827417088)) (.mul (.atom 0) (.atom 1))))))
    (.mul (.atom 14) (.add (.mul (.lit (-9531260928)) (.mul (.atom 0) (.atom 2)))
    (.mul (.atom 14) (.add (.mul (.atom 1) (.add (.mul (.lit (13617331200)) (.atom 1))
    (.mul (.atom 0) (.add (.mul (.lit (-10401177600)) (.atom 4))
    (.mul (.lit (2600294400)) (.atom 5))))))
    (.mul (.atom 14) (.add (.add (.mul (.lit (905112576)) (.atom 14))
    (.mul (.lit (-10849932288)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (-1810225152)) (.atom 5))
    (.mul (.lit (7240900608)) (.atom 4)))))))))))))

noncomputable def adjB9 : Form65 :=
    (.mul (powHW1j (.atom 2) 4) (.mul (powHW1j (.atom 14) 4) (.add (.add (.mul (.lit (1026027648)) (.atom 1))
    (.mul (.lit (-100465920)) (.atom 14)))
    (.mul (.atom 0) (.add (.mul (.lit (200931840)) (.atom 5))
    (.mul (.lit (-803727360)) (.atom 4)))))))

noncomputable def adjC9 : Form65 :=
    (.add (.add (.mul (.lit (-460)) (.atom 14))
    (.mul (.lit (4951)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (920)) (.atom 5))
    (.mul (.lit (-3680)) (.atom 4)))))

noncomputable def adjK9 : Form65 :=
    (.add (.add (.mul (.lit (-1791)) (.atom 1))
    (.mul (.lit (171)) (.atom 14)))
    (.mul (.atom 0) (.add (.mul (.lit (1368)) (.atom 4))
    (.mul (.lit (-342)) (.atom 5)))))


theorem checkAdj9 : identityCheck (subHW1j (cof adjG9 adjB9 adjC9 adjK9)
      (.mul (diagonal 80549904384 8 8) (.atom 9)))=true := by decide +kernel

theorem Obstruction.zero9 (h : Obstruction O σ) (m : ∀j, σ j∈O)
    (sq : σ 0^2= -1) (co : ConstantsIn O)
    {w a t : ResidueField O} (rw : Reduces O (σ 1) w)
    (ra : Reduces O (σ 2) a) (rt : Reduces O (σ 14) t)
    (nw : w≠0) (na : a≠0) (nt : t≠0) : Reduces O (σ 9) 0 :=
  h.diag m sq co rw ra rt nw na nt 80549904384 8 8 9 (by decide)
    _ _ _ _ checkAdj9
noncomputable def adjG12 : Form65 :=
    (.mul (powHW1j (.atom 2) 6) (.mul (powHW1j (.atom 14) 3) (.add (.mul (.lit (305000349696)) (powHW1j (.atom 2) 2))
    (.mul (powHW1j (.atom 14) 2) (.add (.mul (.atom 2) (.add (.mul (.lit (66249031680)) (.mul (.atom 0) (.atom 1)))
    (.add (.mul (.lit (-19062521856)) (.atom 5))
    (.mul (.lit (76250087424)) (.atom 4)))))
    (.mul (.atom 14) (.add (.mul (.lit (19432341504)) (.mul (.atom 0) (.atom 2)))
    (.mul (.atom 14) (.add (.mul (.atom 14) (.add (.mul (.lit (905112576)) (.atom 14))
    (.mul (.atom 0) (.add (.mul (.lit (-1810225152)) (.atom 5))
    (.mul (.lit (7240900608)) (.atom 4))))))
    (.mul (.atom 1) (.add (.add (.mul (.lit (-11612132352)) (.atom 14))
    (.mul (.lit (14712192000)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (-10401177600)) (.atom 4))
    (.mul (.lit (2600294400)) (.atom 5)))))))))))))))

noncomputable def adjB12 : Form65 :=
    (.mul (powHW1j (.atom 2) 4) (.mul (powHW1j (.atom 14) 4) (.add (.mul (.lit (-3214909440)) (.mul (.atom 0) (.atom 2)))
    (.mul (powHW1j (.atom 14) 2) (.add (.add (.mul (.lit (-100465920)) (.atom 14))
    (.mul (.lit (1110630528)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (200931840)) (.atom 5))
    (.mul (.lit (-803727360)) (.atom 4)))))))))

noncomputable def adjC12 : Form65 :=
    (.add (.mul (.lit (-14720)) (.mul (.atom 0) (.atom 2)))
    (.mul (powHW1j (.atom 14) 2) (.add (.add (.mul (.lit (-460)) (.atom 14))
    (.mul (.lit (5294)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (920)) (.atom 5))
    (.mul (.lit (-3680)) (.atom 4)))))))

noncomputable def adjK12 : Form65 :=
    (.add (.mul (.lit (5472)) (.mul (.atom 0) (.atom 2)))
    (.mul (powHW1j (.atom 14) 2) (.add (.add (.mul (.lit (-1935)) (.atom 1))
    (.mul (.lit (171)) (.atom 14)))
    (.mul (.atom 0) (.add (.mul (.lit (1368)) (.atom 4))
    (.mul (.lit (-342)) (.atom 5)))))))


theorem checkAdj12 : identityCheck (subHW1j (cof adjG12 adjB12 adjC12 adjK12)
      (.mul (diagonal 40274952192 8 10) (.atom 12)))=true := by decide +kernel

theorem Obstruction.zero12 (h : Obstruction O σ) (m : ∀j, σ j∈O)
    (sq : σ 0^2= -1) (co : ConstantsIn O)
    {w a t : ResidueField O} (rw : Reduces O (σ 1) w)
    (ra : Reduces O (σ 2) a) (rt : Reduces O (σ 14) t)
    (nw : w≠0) (na : a≠0) (nt : t≠0) : Reduces O (σ 12) 0 :=
  h.diag m sq co rw ra rt nw na nt 40274952192 8 10 12 (by decide)
    _ _ _ _ checkAdj12
noncomputable def adjG11 : Form65 :=
    (.mul (powHW1j (.atom 2) 6) (.mul (powHW1j (.atom 14) 3) (.add (.mul (.atom 2) (.add (.mul (.lit (19062521856)) (.atom 5))
    (.add (.mul (.lit (-76250087424)) (.atom 4))
    (.mul (.lit (-99827417088)) (.mul (.atom 0) (.atom 1))))))
    (.mul (.atom 14) (.add (.mul (.lit (9531260928)) (.mul (.atom 0) (.atom 2)))
    (.mul (.atom 14) (.add (.mul (.atom 1) (.add (.mul (.lit (-13617331200)) (.atom 1))
    (.mul (.atom 0) (.add (.mul (.lit (10401177600)) (.atom 4))
    (.mul (.lit (-2600294400)) (.atom 5))))))
    (.mul (.atom 14) (.add (.add (.mul (.lit (-905112576)) (.atom 14))
    (.mul (.lit (10849932288)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (1810225152)) (.atom 5))
    (.mul (.lit (-7240900608)) (.atom 4)))))))))))))

noncomputable def adjB11 : Form65 :=
    (.mul (powHW1j (.atom 2) 4) (.mul (powHW1j (.atom 14) 4) (.add (.add (.mul (.lit (100465920)) (.atom 14))
    (.mul (.lit (-1012917312)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (-200931840)) (.atom 5))
    (.mul (.lit (803727360)) (.atom 4)))))))

noncomputable def adjC11 : Form65 :=
    (.add (.add (.mul (.lit (460)) (.atom 14))
    (.mul (.lit (-4951)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (-920)) (.atom 5))
    (.mul (.lit (3680)) (.atom 4)))))

noncomputable def adjK11 : Form65 :=
    (.add (.add (.mul (.lit (1791)) (.atom 1))
    (.mul (.lit (-171)) (.atom 14)))
    (.mul (.atom 0) (.add (.mul (.lit (-1368)) (.atom 4))
    (.mul (.lit (342)) (.atom 5)))))


theorem checkAdj11 : identityCheck (subHW1j (cof adjG11 adjB11 adjC11 adjK11)
      (.mul (diagonal 40274952192 8 8) (.atom 11)))=true := by decide +kernel

theorem Obstruction.zero11 (h : Obstruction O σ) (m : ∀j, σ j∈O)
    (sq : σ 0^2= -1) (co : ConstantsIn O)
    {w a t : ResidueField O} (rw : Reduces O (σ 1) w)
    (ra : Reduces O (σ 2) a) (rt : Reduces O (σ 14) t)
    (nw : w≠0) (na : a≠0) (nt : t≠0) : Reduces O (σ 11) 0 :=
  h.diag m sq co rw ra rt nw na nt 40274952192 8 8 11 (by decide)
    _ _ _ _ checkAdj11
noncomputable def adjG13 : Form65 :=
    (.mul (powHW1j (.atom 2) 6) (.mul (powHW1j (.atom 14) 3) (.add (.mul (.lit (9531260928)) (.mul (.atom 0) (.atom 2)))
    (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (-905112576)) (.atom 14))
    (.mul (.lit (1300147200)) (.atom 1)))))))

noncomputable def adjB13 : Form65 :=
    (.mul (.lit (100465920)) (.mul (powHW1j (.atom 2) 4) (powHW1j (.atom 14) 4)))

noncomputable def adjC13 : Form65 :=
    (.lit (460))

noncomputable def adjK13 : Form65 :=
    (.lit (-171))


theorem checkAdj13 : identityCheck (subHW1j (cof adjG13 adjB13 adjC13 adjK13)
      (.mul (diagonal 1288798470144 10 9) (.atom 13)))=true := by decide +kernel

theorem Obstruction.zero13 (h : Obstruction O σ) (m : ∀j, σ j∈O)
    (sq : σ 0^2= -1) (co : ConstantsIn O)
    {w a t : ResidueField O} (rw : Reduces O (σ 1) w)
    (ra : Reduces O (σ 2) a) (rt : Reduces O (σ 14) t)
    (nw : w≠0) (na : a≠0) (nt : t≠0) : Reduces O (σ 13) 0 :=
  h.diag m sq co rw ra rt nw na nt 1288798470144 10 9 13 (by decide)
    _ _ _ _ checkAdj13

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
