import FacesW4d
import ThirdW4d
import ReadW4d
import SlopeW4d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {r : K} {O : ValuationSubring K} {σ : ℕ → K}
variable {M : IntermediateField ℂ K} {a w y : ResidueField O}

noncomputable def System (O : ValuationSubring K) (M : IntermediateField ℂ K)
    (r : K) (σ : ℕ → K) : Prop :=
  let A := σ 9
  let d := σ 10
  let t := σ 13
  let E := Transport4c.base σ
  let x := xi.eval σ
  let z := zc.eval σ
  let p := pc.eval σ
  let U := corrX.eval σ
  let V := corrZ.eval σ
  let T := corrP.eval σ
  let H := corrF.eval σ
  let J := head r t H (T*x+p*U) (T*z+p*V) z p
  let μ := coordM r x z p H J
  let ν := coordN r x z p H J
  let q := normalized p A d
  Field r t x z p U V T H ∧ Transport4c.Rates σ r ∧ Transport4c.Clock O M r ∧
  Center O r x z p ∧ Regular r t x z p U V T H μ ν ∧
  (∀ s n, solves μ ν ((advance r t x z p U V T s)^[n] (row z p H))) ∧
  solves μ ν (Q r t x z p U V T H E (E*Transport4c.calm σ)) ∧
  U/A ∈ O ∧ V/A ∈ O ∧ T/A ∈ O ∧
  (∃ m n : ResidueField O, Faces O σ m n ∧ n ≠ 0 ∧
    Reduces O (μ/A^2) m ∧ Reduces O (ν/A^2) n ∧
    Reduces O (H/A^2) (2*m+n) ∧ Reduces O (J/A^2) ((-5)*m+(-2)*n)) ∧
  D r (A*d) = -(A*d) ∧ q ∈ M ∧
  D r q = t*(T-μ-ν)/((1+p)^2*(A*d)) ∧
  ∃ a w y : ResidueField O, a ≠ 0 ∧ w ≠ 0 ∧ y ≠ 0 ∧ Reduces O (σ 2) a ∧
    Reduces O (σ 11) w ∧ Reduces O d y ∧ Reduces O (T/A) (a*y*w) ∧
    ∀ j : ℕ, Reduces O ((D r)^[j+1] q/E) (a*w)

theorem actual (clock : Transport4c.Clock O M r) (c : Base139 O σ)
    (law : ∀ i : ℕ, i < 16 → r*δ (σ i) = (drive131 i).eval σ)
    (mi : ∀ j, σ j ∈ M) (mp : pc.eval σ ∈ M)
    (ra : Reduces O (σ 2) a) (rw₁ : Reduces O (σ 11) w) (rd : Reduces O (σ 10) y)
    (na : a ≠ 0) (nw : w ≠ 0) (ny : y ≠ 0)
    (lim : Limits140 O σ) (graph : GraphW4a O σ) (units : UnitsW4a O σ)
    (zp : fullP133.eval σ = 0) (zh : fullH133.eval σ = 0) (zg : fullG133.eval σ = 0) :
    System O M r σ := by
  have h := measured c.sq (ra.nonzero na) law zp zh zg
  have eq := Transport4c.rates law
  obtain ⟨mx,mz,mp₀,mu,mv,mt⟩ := shifted c lim
  have cen := h.center clock.co (vanish c.sa c.ng mx) (vanish c.sa c.ng mz)
    (vanish c.sa c.ng mp₀) c.sz (member131 c.mem _) (member131 c.mem _)
  have rg := h.regular c.nz (cen.det1.nonzero one_ne_zero)
  obtain ⟨m,n,f,nn,rm,rn⟩ := faces clock.co c graph units rg.prodM rg.prodN
  have rwgt := logweight eq
  have op : Reduces O (1+pc.eval σ) 1 := by simpa using (Reduces.one O).add cen.hp
  have dq := h.third rg rwgt c.ng (rd.nonzero ny) (op.nonzero one_ne_zero)
  have mq : normalized (pc.eval σ) (σ 9) (σ 10) ∈ M :=
    div_mem mp (mul_mem (add_mem (one_mem M) mp) (mul_mem (mi 9) (mi 10)))
  have rt := slope clock.co c lim ra rd rw₁
  refine ⟨h,eq,clock,cen,rg,rg.iterate,rg.Q _ _,mu,mv,mt,
    ⟨m,n,f,nn,rm,rn,rg.traces cen rm rn⟩,rwgt,mq,dq,a,w,y,na,nw,ny,ra,rw₁,rd,rt,?_⟩
  have da : D r (σ 2) = 0 := law 2 (by decide) |>.trans (by norm_num [drive131,Form65.eval])
  have me : Transport4c.base σ ∈ M := mul_mem (mi 13) (pow_mem (mi 1) 2)
  apply allDerivatives clock (Transport4c.rate_base c eq) me mq (mul_mem (mi 2) (mi 11))
    (ra.mul rw₁) (slow_aw c eq da)
  rw [dq]
  exact firstRate c.ng c.nz c.sa c.gv rd ny cen.hp rt (as_member rm) (as_member rn)

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

