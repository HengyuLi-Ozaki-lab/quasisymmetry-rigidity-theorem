import EntryAS
import SupportAT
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

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {σ : ℕ → K} {s : ℂ} {r : Remaining}

open FourthAT
theorem Physical.scatter (a : Physical h s O r σ) (co : ConstantsIn O) :
    Physical h s O r (FourthAT.scatter h r σ) := by
  have f := a.old
  have z := f.side
  have d := a.law
  have l := d.ext
  have side : Side138 O (FourthAT.scatter h r σ) := by
    refine ⟨?_,z.sq,z.ng,z.nz,z.sz,z.sa⟩
    intro i
    unfold FourthAT.scatter
    split
    · rename_i hb
      have lo := hb.1
      have hi := hb.2
      interval_cases i
      · exact co (r.m₂ 0:ℂ)
      · exact co (r.m₂ 1:ℂ)
      · exact co (r.m₂ 2:ℂ)
      · exact co (r.f₃ 0:ℂ)
      · exact co (r.f₃ 1:ℂ)
      · exact co (r.f₃ 2:ℂ)
      · exact co (r.f₃ 3:ℂ)
      · exact co (r.n₂:ℂ)
    · exact z.mem _
  refine ⟨⟨side,f.at9,f.a,f.b,f.lam,f.w,f.t,f.c5,f.c6,f.c7,f.c8,
    f.x0,f.x1,f.x2,f.x3,f.v0,f.v1,f.v2,f.v3⟩,a.id₀,?_,?_,?_,?_⟩
  · refine ⟨⟨l.sign,l.temp,l.amp,l.inv,l.one,l.pp,l.qq,l.rr,l.d1,l.d2,l.d3⟩,
      d.ns,d.nt,d.az,?_,d.ww,d.s,d.t,d.aa,d.zz,d.pp,d.qq,d.nn,d.mm⟩
    intro j hj ne
    rw [FourthAT.scatter,if_neg (by omega)]
    exact d.fix j hj ne
  · have p := a.rawP
    rw [scaledRawP_eval] at p ⊢
    exact p
  · have p := a.rawH
    rw [scaledRawH_eval] at p ⊢
    exact p
  · have p := a.rawG
    rw [scaledRawG_eval] at p ⊢
    exact p

end QSR.Integration.Ord.AxisField.Lower.OriginAS
