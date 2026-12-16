import AlignedBH
import SimpleBH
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


variable {q : K}

noncomputable def put (σ : ℕ → K) (q : K) (j : ℕ) :=
  if j=9 then al q/σ 14 else if j=10 then ll q else σ j

noncomputable def shadow (σ : ℕ → K) (q : K) := pointAt (put σ q)

theorem putA (nt : σ 14≠0) (q : K) :
    put σ q 9*put σ q 14=al q := div_mul_cancel₀ _ nt

theorem shadowA (nt : σ 14≠0) (q : K) :
    shadow σ q 9*shadow σ q 14=al q := putA nt q

theorem shadowBase (σ : ℕ → K) (q : K) (j : ℕ) (h : wt j=0) :
    σ j=shadow σ q j := by
  have hw : j≠9 ∧ j≠10 ∧ j≠11 ∧ j≠12 ∧ j≠13 ∧ j≠15 ∧ j≠16 ∧ j≠17 := by
    unfold wt at h
    split_ifs at h <;> omega
  rcases hw with ⟨a,b,c,d,e,f,g,k⟩
  simp only [shadow,pointAt,aux,put,atom_evalHW1j,a,b,c,d,e,f,g,k,if_false]

theorem shadowBlank (σ : ℕ → K) (q : K) : shadow σ q 13=0 := Int.cast_zero
theorem shadowX (nt : σ 14≠0) (q : K) :
    shadow σ q 10=(1+al q)*ll q-4*al q-2*al q^2 := by
  change jet10.eval (put σ q)=_
  rw [←putA nt q,show ll q=put σ q 10 from rfl]
  simp only [jet10,add_evalHW1j,mul_evalHW1j,lit_evalHW1j,atom_evalHW1j,Int.cast_neg,Int.cast_ofNat]
  ring

theorem shadowY (nt : σ 14≠0) (q : K) :
    shadow σ q 11=vv (al q) (ll q) := by
  change jet11.eval (put σ q)=_
  rw [←putA nt q,show ll q=put σ q 10 from rfl]
  simp only [jet11,vv,add_evalHW1j,mul_evalHW1j,lit_evalHW1j,atom_evalHW1j,Int.cast_neg,Int.cast_ofNat]
  ring

theorem shadowZ (nt : σ 14≠0) (q : K) :
    shadow σ q 12=zz (al q) (ll q) := by
  change jet12.eval (put σ q)=_
  rw [←putA nt q,show ll q=put σ q 10 from rfl]
  simp only [jet12,zz,add_evalHW1j,mul_evalHW1j,lit_evalHW1j,atom_evalHW1j,Int.cast_neg,Int.cast_ofNat,
    Int.cast_one]
  ring

theorem shadowTail (σ : ℕ → K) (q : K) (j : ℕ) (a : 15≤j) (b : j≤17) :
    ∃ p : Form65, shadow σ q j=shadow σ q 9*(shadow σ q 14*p.eval (put σ q)) := by
  interval_cases j
  · exact ⟨(.add (.add (.lit (-48))
    (.mul (.lit (120)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-696))
    (.mul (.lit (628)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-1952))
    (.mul (.lit (956)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (-2088))
    (.mul (.lit (560)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.lit (-960))
    (.add (.mul (.lit (-160)) (.mul (.atom 9) (.atom 14)))
    (.mul (.lit (112)) (.atom 10)))))))))))))))),rfl⟩
  · exact ⟨(.add (.add (.lit (8))
    (.mul (.lit (-10)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (40))
    (.mul (.lit (-20)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (.lit (12)) (.mul (.atom 9) (.atom 14)))
    (.add (.lit (42))
    (.mul (.lit (-8)) (.atom 10)))))))))),rfl⟩
  · exact ⟨(.add (.add (.lit (32))
    (.mul (.lit (-76)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (488))
    (.mul (.lit (-468)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (1540))
    (.mul (.lit (-804)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.add (.lit (1812))
    (.mul (.lit (-518)) (.atom 10)))
    (.mul (.atom 9) (.mul (.atom 14) (.add (.mul (.lit (160)) (.mul (.atom 9) (.atom 14)))
    (.add (.lit (900))
    (.mul (.lit (-112)) (.atom 10)))))))))))))))),rfl⟩

theorem evalMem (O : ValuationSubring K) (i : ∀ j, σ j∈O) (p : Form65) : p.eval σ∈O := by
  induction p with
  | lit n => exact intCast_mem O.toSubring n
  | atom j => exact i j
  | add u v a b => exact O.toSubring.add_mem a b
  | mul u v a b => exact O.toSubring.mul_mem a b

theorem tailBound (σ : ℕ → K) (q : K) (i : ∀ j, put σ q j∈O)
    (l : slope (shadow σ q)∈O) (j : ℕ) (a : 15≤j) (b : j≤17) :
    decode (shadow σ q) j∈O := by
  obtain ⟨p,r⟩ := shadowTail σ q j a b
  have t : half (shadow σ q)∈O :=
    O.toSubring.mul_mem (O.toSubring.mul_mem (ofNat_mem _ 2) (i 2)) (i 14)
  rw [dcRest _ j a b,rad,div_pow,div_div_eq_mul_div,r,←mul_assoc,
      ←div_mul_eq_mul_div,←div_mul_eq_mul_div]
  exact O.toSubring.mul_mem (O.toSubring.mul_mem l (evalMem _ i p)) (O.pow_mem t 2)

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
