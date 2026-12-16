import SolBE
import RowsBE
import AnchorBF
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


noncomputable def quad : Form65 :=
  (.add (powHW1j (.atom 10) 2)
    (.mul (.atom 9) (.mul (.atom 14) (.add (.lit (-4))
    (.mul (.lit (-2)) (.mul (.atom 9) (.atom 14)))))))

noncomputable def jet10 : Form65 :=
  (.add (.atom 10)
    (.mul (.atom 9) (.mul (.atom 14) (.add (.lit (-4))
    (.add (.mul (.lit (-2)) (.mul (.atom 9) (.atom 14)))
    (.atom 10))))))

noncomputable def jet11 : Form65 :=
  (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-12))
    (.mul (.lit (16)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-54))
    (.mul (.lit (24)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.lit (-48))
    (.add (.mul (.lit (-12)) (.mul (.atom 9) (.atom 14)))
    (.mul (.lit (8)) (.atom 10))))))))))))

noncomputable def jet12 : Form65 :=
  (.mul (.atom 9) (.mul (.atom 14) (.add (.lit (2))
    (.add (.mul (.lit (2)) (.mul (.atom 9) (.atom 14)))
    (.mul (.lit (-1)) (.atom 10))))))

noncomputable def jet13 : Form65 :=
  (.lit 0)

noncomputable def jet15 : Form65 :=
  (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-48))
    (.mul (.lit (120)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-696))
    (.mul (.lit (628)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-1952))
    (.mul (.lit (956)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-2088))
    (.mul (.lit (560)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.lit (-960))
    (.add (.mul (.lit (-160)) (.mul (.atom 9) (.atom 14)))
    (.mul (.lit (112)) (.atom 10))))))))))))))))))

noncomputable def jet16 : Form65 :=
  (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (8))
    (.mul (.lit (-10)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (40))
    (.mul (.lit (-20)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (.lit (12)) (.mul (.atom 9) (.atom 14)))
    (.add (.lit (42))
    (.mul (.lit (-8)) (.atom 10))))))))))))

noncomputable def jet17 : Form65 :=
  (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (32))
    (.mul (.lit (-76)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (488))
    (.mul (.lit (-468)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (1540))
    (.mul (.lit (-804)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (1812))
    (.mul (.lit (-518)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (.lit (160)) (.mul (.atom 9) (.atom 14)))
    (.add (.lit (900))
    (.mul (.lit (-112)) (.atom 10))))))))))))))))))

noncomputable def aux (j : ℕ) : Form65 :=
  if j=10 then jet10 else
  if j=11 then jet11 else
  if j=12 then jet12 else
  if j=13 then jet13 else
  if j=15 then jet15 else
  if j=16 then jet16 else
  if j=17 then jet17 else
  .atom j

noncomputable def pointAt (σ : ℕ → K) (j : ℕ) := (aux j).eval σ

noncomputable def vanishes (P E : Form65) : Bool :=
  exactBF (subHW1j (mapForm aux P) (.mul quad E))

theorem vanishesAt {P E : Form65} (e : vanishes P E=true)
    (i : σ 0 ^ 2= -1) (z : quad.eval σ=0) : P.eval (pointAt σ)=0 := by
  have h := exact_eval (p:=subHW1j (mapForm aux P) (.mul quad E)) i e
  rw [subHW1j_eval,mul_evalHW1j,evalMap,z,zero_mul,sub_zero] at h
  exact h

theorem quadEval (σ : ℕ → K) :
    quad.eval σ=σ 10^2-4*(σ 9*σ 14)-2*(σ 9*σ 14)^2 := by
  simp only [quad,mul_evalHW1j,add_evalHW1j,powHW1j_eval,atom_evalHW1j,lit_evalHW1j,
    Int.cast_neg,Int.cast_ofNat,Int.cast_one]
  ring

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
