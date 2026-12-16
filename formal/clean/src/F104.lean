import Transport102
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

/-- In case III the t-dependent terms in the logarithmic transport
of V/E cancel against the drift correction in F/E. -/
theorem f104 (h : Ready u m) {O : ValuationSubring K}
    {η ρ E V F : K} {d t : ResidueField O}
    (co : ConstantsIn O) (tan : Tangent69 h O η) (nd : d ≠ 0)
    (scale : Reduces O (η/ρ) d) (ne : E ≠ 0) (rate : ρ*δ E=(1-(V-1))*E)
    (rv : Reduces O V 0) (mem : V/E ∈ intrinsic h) (nt : t ≠ 0)
    (dt : Pair74 h O η 1 t (d*(t*(1-t))))
    (rv1 : Reduces O (V/E) (2-5/t)) (dv : ρ*δ V=F-(1+2*(V-1))*V) :
    Reduces O (F/E) (-3) := by
  have c₂ : Pair74 h O η 1 2 0 := by
    simpa only [map_ofNat] using (Pair74.cst (h:=h) (η:=η) co (2:ℂ))
  have c₅ : Pair74 h O η 1 5 0 := by
    simpa only [map_ofNat] using (Pair74.cst (h:=h) (η:=η) co (5:ℂ))
  have dy : Pair74 h O η 1 (2-5/t) (d*(5/t-5)) := by
    rw [sub_eq_add_neg (2:ResidueField O)]
    convert c₂.add (negPair74 (divPair79 c₅ dt nt)) using 1
    field_simp
    ring
  have tr := transport102 h tan nd scale ne rate rv mem rv1 dy
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have c := (Reduces.one O).add (two.mul (rv.sub (Reduces.one O)))
  convert tr.add (c.mul rv1) using 1
  · rw [dv]
    ring
  · ring

end QSR.Integration.Ord.AxisField.Lower

