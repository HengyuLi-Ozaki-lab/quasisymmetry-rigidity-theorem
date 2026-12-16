import WitnessCubicI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT.U2.GenI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
attribute [local instance] czW1f
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 150000
variable {O : ValuationSubring K} {σ : ℕ → K} {x y : K} {p q : Data}

variable {ν : ℕ → K}
noncomputable def jet2vAI (ν : ℕ → K) (j : ℕ) : K :=
  let η := ν 0
  let P := ν 1-2
  let T := ν 2
  let S := 2*ν 3
  let z := ν 4
  let I := ν 5
  let JAI := ν 6
  let dI := ν 7
  let dJ := ν 8
  let ddJ := ν 9
  let w := ν 10
  let a := ν 11*ν 3
  let b := ν 12
  let l := ν 13
  let r := -(ν 11)/(2*ν 3)
  let f := f2k P I
  let k₃ := j2k P I dI
  let z₁ := z*d2k P JAI
  let z₂ := z*g2k P I JAI dJ
  let z₃ := z*i2k P I JAI dI dJ ddJ
  let A := S*(1-η*w)+η*z
  let w₁ := A/T-w^2-a*b
  let B := S*(P-η^2*w₁)+η*z₁
  let w₂ := (B-2*A)/T-2*η*w*w₁
  let C := S*(f-η^2*w₂)+η*z₂
  let w₃ := (C-4*B+(4-2*P)*A)/T-2*η^2*w₁^2-2*η*w*w₂
  let E := S*(k₃-η^2*w₃)+η*z₃
  if j=0 ∨ j=2 then 1 else
  if 3≤j ∧ j≤16 then ν (j+9) else
  if j=41 then w else
  if j=42 then 1 else
  if j=43 then P else
  if j=44 then f else
  if j=45 then k₃ else
  if j=52 then r*(a*l*η-a^2*η^2/T-A) else
  if j=53 then r*(2*a^2*η^2/T-B) else
  if j=54 then r*(-a^2*η^2*(4-2*P)/T-C) else
  if j=55 then r*(-a^2*η^2*(-8+12*P-2*f)/T-E) else 0

noncomputable def JAI (j : ℕ) : Term55 :=
  let e : Term55 := (.atom 3)
  let p : Term55 := (.sub (.atom 11) (.lit 2))
  let t : Term55 := (.atom 0)
  let s : Term55 := (.mul (.lit 2) (.atom 2))
  let z : Term55 := (.atom 4)
  let a : Term55 := (.mul (.atom 1) (.atom 2))
  let b : Term55 := (.atom 12)
  let w : Term55 := (.atom 10)
  let L : Term55 := (.atom 13)
  let r : Term55 := (.div (.neg (.atom 1)) (.mul (.lit 2) (.atom 2)))
  let q : Term55 := (.add (.mul (.neg p) (.add p (.lit 2))) (.atom 5))
  let f : Term55 := (.add q (.mul (.lit 2) (.pow p 2)))
  let h : Term55 := (.add (.add (.add (.mul (.sub (.mul (.neg (.lit 2)) p) (.lit 2)) q) (.atom 7)) (.mul (.mul (.lit 7) p) q)) (.mul (.lit 6) (.pow p 3)))
  let d : Term55 := (.add (.lit 2) (.atom 6))
  let n : Term55 := (.add (.add p (.lit 2)) (.atom 6))
  let g : Term55 := (.add (.atom 8) (.mul n d))
  let i : Term55 := (.add (.add (.add (.atom 9) (.mul (.add q (.atom 8)) d)) (.mul n (.atom 8))) (.mul (.add p n) g))
  let A : Term55 := (.add (.mul s (.sub (.lit 1) (.mul e w))) (.mul e z))
  let w1 : Term55 := (.sub (.sub (.div A t) (.pow w 2)) (.mul a b))
  let B : Term55 := (.add (.mul s (.sub p (.mul (.pow e 2) w1))) (.mul e (.mul z d)))
  let w2 : Term55 := (.sub (.div (.sub B (.mul (.lit 2) A)) t) (.mul (.mul (.mul (.lit 2) e) w) w1))
  let C : Term55 := (.add (.mul s (.sub f (.mul (.pow e 2) w2))) (.mul e (.mul z g)))
  let w3 : Term55 := (.sub (.sub (.div (.add (.sub C (.mul (.lit 4) B)) (.mul (.sub (.lit 4) (.mul (.lit 2) p)) A)) t) (.mul (.mul (.lit 2) (.pow e 2)) (.pow w1 2))) (.mul (.mul (.mul (.lit 2) e) w) w2))
  let D : Term55 := (.add (.mul s (.sub h (.mul (.pow e 2) w3))) (.mul e (.mul z i)))
  let u : Term55 := (.mul r (.sub (.sub (.mul (.mul a L) e) (.div (.mul (.pow a 2) (.pow e 2)) t)) A))
  let v : Term55 := (.mul r (.sub (.div (.mul (.mul (.lit 2) (.pow a 2)) (.pow e 2)) t) B))
  let j4 : Term55 := (.mul r (.sub (.div (.mul (.mul (.neg (.pow a 2)) (.pow e 2)) (.sub (.lit 4) (.mul (.lit 2) p))) t) C))
  let j5 : Term55 := (.mul r (.sub (.div (.mul (.mul (.neg (.pow a 2)) (.pow e 2)) (.sub (.add (.neg (.lit 8)) (.mul (.lit 12) p)) (.mul (.lit 2) f))) t) D))
  if j=0 ∨ j=2 then .lit 1 else
  if 3≤j ∧ j≤16 then .atom (j+9) else
  if j=41 then w else
  if j=42 then .lit 1 else
  if j=43 then p else
  if j=44 then f else
  if j=45 then h else
  if j=52 then u else
  if j=53 then v else
  if j=54 then j4 else
  if j=55 then j5 else .lit 0


noncomputable def jetsAI (j : ℕ) := runCode (JAI j)
theorem evalJAI (ν : ℕ → K) (j : ℕ) : pval (table ν) (JAI j) = jet2vAI ν j := by
  have atom (n : ℕ) : pval (table ν) (.atom n) = table ν n := rfl
  have lit (n : ℕ) : pval (table ν) (.lit n) = (n:K) := rfl
  have add (p q : Term55) : pval (table ν) (.add p q) = pval (table ν) p + pval (table ν) q := rfl
  have mul (p q : Term55) : pval (table ν) (.mul p q) = pval (table ν) p * pval (table ν) q := rfl
  have div (p q : Term55) : pval (table ν) (.div p q) = pval (table ν) p / pval (table ν) q := rfl
  have sub (p q : Term55) : pval (table ν) (.sub p q) = pval (table ν) p - pval (table ν) q := rfl
  have pow (p : Term55) (n : ℕ) : pval (table ν) (.pow p n) = pval (table ν) p ^ n := rfl
  have neg (p : Term55) : pval (table ν) (.neg p) = -pval (table ν) p := rfl
  unfold JAI jet2vAI
  dsimp only
  have iteV (c : Prop) [Decidable c] (x y : Term55) :
      pval (table ν) (if c then x else y) = if c then pval (table ν) x else pval (table ν) y := by
    split <;> rfl
  have main (h : 3≤j ∧ j≤16) : table ν (j+9) = ν (j+9) := by
    unfold table
    rw [if_neg (show j+9≠0 by omega),if_neg (show j+9≠1 by omega),
        if_neg (show j+9≠2 by omega),if_neg (show j+9≠3 by omega),if_neg (show j+9≠11 by omega)]
  simp only [iteV,atom,lit,add,mul,div,sub,pow,neg,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat,f2k,j2k,d2k,g2k,i2k,n2k,dq2k,q2k,v2k]
  by_cases g : 3≤j ∧ j≤16
  · rw [main g]
    rfl
  · simp only [if_neg g]
    rfl

noncomputable def concreteAI (m : ℕ) (p : Data) := row jetsAI m p.d p.p
theorem concrete_specAI (v : Env2v O ν) (m : ℕ) (p : Data) :
    Mod O (table ν) (Scale2s.sum (jet2vAI ν) (ν 0) (ν 2) (ν 11*ν 3) m p.d p.p)
      (concreteAI m p) := by
  apply row_spec (env v)
  intro i
  rw [←evalJAI]
  exact pval_spec _ (env v).nz _

end QSR.Integration.Ord.AxisField.Lower.PackT.U2.GenI

