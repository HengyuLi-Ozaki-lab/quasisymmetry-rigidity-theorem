import RankBG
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

variable {O : ValuationSubring K} {σ : ℕ → K} {ω x : K}

theorem selfNotTinyBG (O : ValuationSubring K) {x : K} (n : x≠0) (z : Tiny134 O x x) : False := by
  unfold Tiny134 at z
  rw [div_self n] at z
  exact one_ne_zero ((Reduces.one O).unique z)

theorem selfMemBG (O : ValuationSubring K) {x : K} (n : x≠0) : x/x∈O := by
  rw [div_self n];exact O.one_mem

theorem DataLineBG.fix (d : DataLineBG O σ)
    (L : ∀ {ω : K}, QuadBG.Setup O σ ω → LinesBG O σ ω) :
    QuadBG.Setup O σ (σ 10^2) ∧ Reduces O (σ 9) (1/4) := by
  have nr := pow_ne_zero 2 d.nr
  have sx := d.sr.pow 2
  rw [zero_pow (by decide : 2≠0)] at sx
  have badz (nz : σ 12≠0) (r : Tiny134 O (σ 12) (σ 10^2)) (ee : σ 11/σ 12∈O) : False := by
    have l := L ⟨d.mem,d.nr,d.sr,nz,d.sz,as_member r,ee,selfMemBG O nz⟩
    exact selfNotTinyBG O nz (l.cancel d r).2
  have iy : σ 11/σ 10^2∈O := by
    by_contra h
    obtain ⟨ny,r⟩ := swapTiny h
    by_cases hz : σ 12/σ 11∈O
    · have m := L ⟨d.mem,d.nr,d.sr,ny,d.se,as_member r,selfMemBG O ny,hz⟩
      exact selfNotTinyBG O ny (m.cancel d r).1
    · obtain ⟨nz,g⟩ := swapTiny hz
      exact badz nz (passDen ny (as_member r) g) (as_member g)
  have iz : σ 12/σ 10^2∈O := by
    by_contra h
    obtain ⟨nz,r⟩ := swapTiny h
    exact badz nz r (passMem nr iy (as_member r))
  have s : QuadBG.Setup O σ (σ 10^2) := ⟨d.mem,d.nr,d.sr,nr,sx,selfMemBG O nr,iy,iz⟩
  exact ⟨s,(L s).quarter d⟩

end QSR.Integration.Ord.AxisField.Lower.OriginAS
