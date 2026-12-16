import SharpW4h
import DetectW4h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Face4h
open Drift4d

variable {O : ValuationSubring K} {σ : ℕ → K} {M : IntermediateField ℂ K} {r : K}

noncomputable def Result (O : ValuationSubring K) (σ : ℕ → K) (i : ℂ)
    (a b l q j k n : ℝ) : Prop :=
  let E := Transport4c.base σ
  let A := σ 9
  let t := chart σ
  let s := E^4*candidate.eval t + E^5*high.eval t
  i^2 = -1 ∧ At O A 3 s ∧ At O A 2 (high.eval t) ∧ (A/E ∈ O → At O A 3 (s/E)) ∧
  (E^3/A ∈ O ∨ ∃ p : ℝ, (p=0 ∨ p=1) ∧ Drift4d.Fits O σ (realInclusion p) ∧
    q=3*l ∧ k=0 ∧ j=b*l/2+(4*p-1)/6 ∧ n=a*l/2-a*(7-p)/(3*b))

theorem result {w : ResidueField O} {i : ℂ} {a b l q j k n : ℝ}
    (co : ConstantsIn O) (c : Base139 O σ) (lim : Limits140 O σ) (graph : GraphW4a O σ)
    (sys : Drift4d.System O M r σ)
    (ex : Drift4d.Expansion O σ r i a b l q j k n)
    (mi : ∀ j, σ j ∈ M) (law : ∀ j, j < 16 → r*δ (σ j)=(drive131 j).eval σ)
    (hw : Reduces O (σ 11) w)
    (tw : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
          Transcendental ℂ w)
    (hi : σ 0 = algebraMap ℂ K i) (ha : σ 2 = realInclusion a) (hb : σ 3 = realInclusion b)
    (hl : σ 4 = realInclusion l) (hq : σ 5 = realInclusion q)
    (h₀ : σ 6 = realInclusion j) (h₁ : σ 7 = realInclusion k) (h₂ : σ 8 = realInclusion n)
    (ab : 0 < a*b) (sq : i^2 = -1) : Result O σ i a b l q j k n := by
  have h := obtainLaw c lim graph sys law
  obtain ⟨g,u,v⟩ := h.results sys.2.2.1 (fun j => formMem mi (back j))
  obtain ⟨_,_,_,_,reg,_,_,_,_,_,f,_,_,_,_,_,_,na,_,ny,ra,_,rd,_⟩ := sys
  obtain ⟨_,_,_,_,rm,rn,_⟩ := f
  obtain ⟨ne,se⟩ := Transport4c.scale_base c
  have e := h.jump obstruct g u v
  rw [chartE] at e
  have zero : At O (σ 9) 3 (at0.eval (chart σ)/chart σ 13) := by
    rw [chartE]
    exact orig c.nz c.gv h.pts.pp (as_member rm) (as_member rn) reg.prodM reg.prodN
  have s := fun (a : σ 9/chart σ 13 ∈ O) => sharper h c.ng (by rw [chartE]; exact ne) a zero g u v
  rw [chartE] at s
  refine ⟨sq,e,upper h.pts,s,?_⟩
  rcases alternative3 (O:=O) (E:=Transport4c.base σ) c.ng with bnd|tiny
  · exact .inl bnd
  obtain ⟨p,hp,fit,_⟩ := ex
  have t : σ 9/Transport4c.base σ ∈ O := by
    rw [show σ 9/Transport4c.base σ = σ 9/(Transport4c.base σ)^3*(Transport4c.base σ)^2 by field_simp [ne] <;> ring]
    exact O.mul_mem _ _ (as_member tiny) (as_member (se.pow 2))
  have test := forceQuad co c ra na rd ny fit (detect3 c.ng ne se tiny (upper h.pts) (s t))
  exact .inr ⟨p,hp,fit,restriction co hw tw hi ha hb hl hq h₀ h₁ h₂ ab sq
    (by rcases hp with rfl|rfl <;> norm_num) test⟩

end Face4h
end QSR.Integration.Ord.AxisField.Lower

