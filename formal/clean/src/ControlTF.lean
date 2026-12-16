import DominantTF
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
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {E s ρ x y z v : K} {d A B C : ResidueField O}


def Rigid (h : Ready u m) (O : ValuationSubring K) (E x y z : K) : Prop :=
  ∀ {s ρ d}, Frame h O E s ρ d → PosIW1i d → PosIW1i (2-d) →
    x/s∈O → y/s∈O → z/s∈O →
    ∀ {A B C}, Reduces O (gap E x/ρ) A → Reduces O (gap E y/ρ) B →
      Reduces O (gap E z/ρ) C → A=0 ∧ B=0 ∧ C=0

theorem Rigid.silent (k : Rigid h O E x y z)
    (p : Frame h O E s ρ d) (a : PosIW1i d) (b : PosIW1i (2-d))
    (xx : x/s∈O) (yy : y/s∈O) (zz : z/s∈O)
    (rx : gap E x/ρ∈O) (ry : gap E y/ρ∈O) (rz : gap E z/ρ∈O) :
    Reduces O (gap E x/ρ) 0 ∧ Reduces O (gap E y/ρ) 0 ∧ Reduces O (gap E z/ρ) 0 := by
  obtain ⟨_,u⟩ := EqualAD.datum _ rx
  obtain ⟨_,v⟩ := EqualAD.datum _ ry
  obtain ⟨_,w⟩ := EqualAD.datum _ rz
  obtain ⟨rfl,rfl,rfl⟩ := k p a b xx yy zz u v w
  exact ⟨u,v,w⟩

theorem Clock.first (g : Clock h O E)
    (mx : x∈intrinsic h) (my : y∈intrinsic h) (mz : z∈intrinsic h)
    (sx : Reduces O x 0) (sy : Reduces O y 0) (sz : Reduces O z 0)
    (k : Rigid h O E x y z) :
    x/E∈O ∧ y/E∈O ∧ z/E∈O := by
  by_contra n
  obtain ⟨ρ,nr,e,rx,ry,rz,se⟩ := select O g.ne n
  have mr : ρ∈intrinsic h := pick (P:=fun t => t∈intrinsic h) e mx my mz
  have sr := pick (P:=fun t => Reduces O t 0) e sx sy sz
  have ss : Reduces O (ρ^2/ρ) 0 := by rw [sq,mul_div_cancel_right₀ _ nr]; exact sr
  obtain ⟨d,p,a,b⟩ := g.frame sr nr mr nr (as_member se)
    (by rw [div_self nr];exact O.one_mem) ss
  obtain ⟨u,v,w⟩ := k.silent p a b rx ry rz (g.gapBound mx rx) (g.gapBound my ry) (g.gapBound mz rz)
  have r0 := pick (P:=fun t => Reduces O (gap E t/ρ) 0) e u v w
  change Reduces O (gap E ρ/ρ) 0 at r0
  rw [gap,act,sub_div,div_self nr] at r0
  exact g.rateNotOne nr mr se p.dr (sub_eq_zero.mp ((p.dr.sub (Reduces.one O)).unique r0))

theorem Clock.second (g : Clock h O E)
    (mx : x∈intrinsic h) (my : y∈intrinsic h) (mz : z∈intrinsic h)
    (sx : Reduces O x 0) (sy : Reduces O y 0) (sz : Reduces O z 0)
    (k : Rigid h O E x y z) :
    x/E∈O ∧ y/E∈O ∧ z/E∈O ∧ gap E y/E^2∈O := by
  obtain ⟨xx,yy,zz⟩ := g.first mx my mz sx sy sz k
  refine ⟨xx,yy,zz,?_⟩
  by_contra n
  have bad : ¬(gap E x/E^2∈O ∧ gap E y/E^2∈O ∧ gap E z/E^2∈O) := fun t => n t.2.1
  obtain ⟨ρ,nr,e,rx,ry,rz,se⟩ := select O (pow_ne_zero 2 g.ne) bad
  have mr := pick (P:=fun t => t∈intrinsic h) e (g.gapMem mx) (g.gapMem my) (g.gapMem mz)
  have sr := pick (P:=fun t => t/E∈O) e (g.gapBound mx xx) (g.gapBound my yy) (g.gapBound mz zz)
  obtain ⟨d,p,a,b⟩ := g.frame g.se g.ne mr nr
    (by rw [div_self g.ne];exact O.one_mem) sr se
  obtain ⟨u,v,w⟩ := k.silent p a b xx yy zz rx ry rz
  have r0 := pick (P:=fun t => Reduces O (t/ρ) 0) e u v w
  change Reduces O (ρ/ρ) 0 at r0
  rw [div_self nr] at r0
  exact one_ne_zero ((Reduces.one O).unique r0)

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
