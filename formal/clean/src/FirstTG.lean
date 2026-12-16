import SamplesTG
import BaseTG
import CenterGe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTG
open FaceZ





open Time0s Time0t EndW0r CommonTF CommonTB
variable {s z x E : K} {d y u0 : ResidueField O}


variable {V' S M : K} {a b q t κ : ResidueField O} {i : ℂ}

theorem negative (g : Clock h O E) (ms : S∈intrinsic h) (ns : S≠0)
    (sm : Reduces O S⁻¹ 0) (ds : Reduces O (E*δ S/S) d) :
    PosIW1i (-d) := by
  apply g.strict _ (inv_mem ms) (inv_ne_zero ns) sm
  rw [show E*δ S⁻¹/S⁻¹ = -(E*δ S/S) by
    rw [Derivation.leibniz_inv,smul_eq_mul];field_simp;ring]
  exact ds.neg

theorem positive (g : Clock h O E) (ms : S∈intrinsic h) (ns : S≠0)
    (mm : M∈intrinsic h) (nm : M≠0) (small : Reduces O (S/M) 0)
    (ds : Reduces O (E*δ S/S) d) (dm : Reduces O (E*δ M/M) y) :
    PosIW1i (d-y) := by
  apply g.strict _ (div_mem ms mm) (div_ne_zero ns nm) small
  convert ds.sub dm using 1
  rw [div_eq_mul_inv S M,Derivation.leibniz,Derivation.leibniz_inv]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem Place.isotropic (p : Place h O) (r : Remaining) (rows : FieldRows h r)
    (g : Clock h O E) (ms : S∈intrinsic h) (ns : S≠0)
    (sis : Reduces O S⁻¹ 0) (ses : Reduces O (E*S) 0)
    (vx : Reduces O (X h/S) a) (vt : Reduces O (torque h/S) b)
    (one : a=1 ∨ b=1) : a≠0 ∧ (-b/a)^2= -1 := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  obtain ⟨d,ds⟩ := EqualAD.datum _ (g.log S ms)
  have rd : Reduces O (S/S) 1 := by rw [div_self ns];exact Reduces.one O
  have rq : Reduces O (E/S) 0 := by
    rw [div_eq_mul_inv]
    exact smulW1f g.se (as_member sis)
  obtain ⟨ρ,z⟩ := (p.old r).sample g (frame_x h) (torsion_mem h) ms ns ms ns
    sis ses ds ds vx vt rd rq
  have f := formulaBase ρ (verify g.co z.project_at (normalizeFirst E ns (actualR r rows) sizeBase) codeBase)
  rw [z.x,z.t,z.l,z.m] at f
  have eq : ρ 2=putConstant p.co (m.a:ℂ) := z.lead2.unique (p.co.specialize _)
  rw [eq] at f
  exact CommonTG.isotropic ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
    (negative g ms ns sis ds) one f

theorem Place.shear (p : Place h O) (r : Remaining) (rows : FieldRows h r)
    (g : Clock h O E) (o : ¬(X h∈O ∧ torque h∈O)) :
    X h≠0 ∧ Reduces O (X h)⁻¹ 0 ∧ ∃ i : ℂ, i^2= -1 ∧ Reduces O (shift h i/X h) 0 := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  have n : ¬(X h/(1:K)∈O ∧ torque h/1∈O ∧ (0:K)/1∈O) :=
    fun z => o (by simpa only [div_one] using And.intro z.1 z.2.1)
  obtain ⟨S,ns,c,ix,it,_,sis⟩ := CommonTF.select O one_ne_zero n
  rw [one_div] at sis
  have e := c.imp_right (fun w => w.resolve_right ns)
  have ms : S∈intrinsic h := e.elim (fun u => u.symm ▸ frame_x h) (fun u => u.symm ▸ torsion_mem h)
  have ses : Reduces O (E*S) 0 := by
    rcases e with u|u
    · rw [u];exact (p.slow g).1
    rw [u];exact (p.slow g).2
  obtain ⟨a,vx⟩ := EqualAD.datum _ ix
  obtain ⟨b,vt⟩ := EqualAD.datum _ it
  have one : a=1 ∨ b=1 := by
    rcases e with u|u
    · rw [←u,div_self ns] at vx
      exact Or.inl (vx.unique (Reduces.one O))
    rw [←u,div_self ns] at vt
    exact Or.inr (vt.unique (Reduces.one O))
  obtain ⟨na,ii⟩ := p.isotropic r rows g ms ns sis ses vx vt one
  obtain ⟨i,hi⟩ := FastGe.pick p.co (-b/a) (-1) (by rw [map_neg,map_one];exact ii)
  have si : i^2= -1 := by
    apply (putConstant p.co).injective
    rw [map_pow,←hi,map_neg,map_one,ii]
  have xx : Reduces O (X h)⁻¹ 0 := by
    have q := sis.div vx na
    rw [zero_div,div_eq_mul_inv _ (X h/S),inv_div,←mul_div_assoc,inv_mul_cancel₀ ns,one_div] at q
    exact q
  have rz := smulW1f sis (p.tilt_mem i)
  have rl : Reduces O (S⁻¹*(realInclusion m.lam/2)) 0 :=
    smulW1f sis (by simpa only [map_div₀,map_ofNat] using p.co ((m.lam:ℂ)/2))
  have lv : Reduces O (shift h i/S) 0 := by
    convert (vt.sub ((p.co.specialize i).mul (rz.sub vx))).sub rl using 1
    · unfold CommonTB.shift turn
      simp only [div_eq_mul_inv]
      ring
    rw [←hi]
    field_simp
  have nx : X h≠0 := by intro eq; exact vx.nonzero na (by rw [eq,zero_div])
  refine ⟨nx,xx,i,si,?_⟩
  have sm := lv.div vx na
  rwa [div_div_div_cancel_right₀ ns,zero_div] at sm

end CommonTG
end QSR.Integration.Ord.AxisField.Lower
