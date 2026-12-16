import Field61
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h))

include p in
theorem general_ends (rows : FieldRows h r)
    (cu : residue O c.U = 0)
    {i t a b : ResidueField O}
    (g : FourData h r c (residue O c.V) t i a b) :
    ∃ X Y Z : ResidueField O,
      let z := residue O c.e
      let v := residue O c.V
      let μ := putConstant p.base
      ThreeRates z 1 v t i a b X Y Z ∧
      EndRows z 1 v t (μ (m.b:ℂ)/μ (m.a:ℂ)) (μ (m.lam:ℂ)/μ (m.a:ℂ)) i a b X Y Z := by
  obtain ⟨X,Y,Z,W,hx,hy,hz,hw,rates,_⟩ := measured_rates h r p c rows g
  have known : KnownSix h c := by
    intro n lo le
    interval_cases n
    · change ((δ (k h))⁻¹)^1*(c.e:K)^0*δ (k h) ∈ O ∧
        ((δ (k h))⁻¹)^1*(c.e:K)^0*δ (j h) ∈ O
      rw [pow_one,pow_zero,mul_one]
      exact ⟨as_member g.dk,as_member (p.small.mul p.rate)⟩
    · exact ⟨as_member g.k2,as_member g.j2⟩
    · exact ⟨as_member g.k3,as_member g.j3⟩
    · exact ⟨as_member g.k4,as_member g.j4⟩
    · exact ⟨as_member hx,as_member hy⟩
    · exact ⟨as_member hz,as_member hw⟩
  have hidden := hidden_band h r p c rows known
  obtain ⟨e0,e1⟩ := head_zero h r p c known (hidden.residue_zero p.small)
    (hidden.diff.residue_zero p.small)
  have lo := (level60_0 h r p c cu g.k3 g.j3 g.k4 g.j4 hx hy).unique e0
  have ul := (level60_1 h r p c cu g.k3 g.j3 g.k4 g.j4 hx hy hz hw).unique e1
  have nz : putConstant p.base (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  exact ⟨X,Y,Z,rates,finish_limits nz lo ul⟩

theorem zero_forbidden {F : Type} [Field F] [CharZero F]
    {z v t i a b x y X Y Z : F}
    (alt : z=1 ∨ z=0 ∧ v=1)
    (fi : FirstRow z 1 0 v i) (se : SecondRow z 1 0 v i t 1 a)
    (ang : Angular61 z 1 0 v i t b)
    (eq : rowG57 z 1 v t x y i a b=0)
    (rr : ThreeRates z 1 v t i a b X Y Z)
    (el : EndRows z 1 v t x y i a b X Y Z) : False := by
  apply no_limit alt
  apply finite_center (x:=x) (y:=y) (i3:=i) (i4:=a) (j4:=b) (i5:=X) (j5:=Y) (i6:=Z)
  unfold FirstRow at fi
  unfold SecondRow at se
  unfold Angular61 at ang
  refine ⟨?_,?_,?_,last_rows rr eq el⟩
  · linear_combination fi
  · linear_combination se
  · linear_combination ang


end QSR.Integration.Ord.AxisField.Fast
