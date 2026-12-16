import RawTT
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTT
open FaceZ





open Series0ax Labels0au
variable {F : Type} [Field F] [CharZero F]
variable {σ : ℕ→F} {d0 : Vec}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000000
set_option maxRecDepth 360000

variable {L w x t : ℕ→F} {X H l D M N J : F}

theorem compress_ok (nz : basis σ ≠ 0) (u : Input σ d0)
    (hM : σ 6 = -(σ 0^2*σ 2^2)) : Input σ (compress d0) := by
  intro i
  rw [compress]
  split
  · next h =>
    subst i
    rw [hM]
    exact run_correct (τ:=σ) nz u (.neg (.mul (.pow (.atom 0) 2) (.pow (.atom 2) 2)))
  · exact u i

theorem mass_ok (e : Slow0bc.Laws L w x t) (g : Labels L X H l D M N) :
    M= -(w 0^2*L 3^2) := by
  rw [e.sq,←g.mass];ring

theorem symbols_ok (e : Slow0bc.Laws L w x t) (g : Labels L X H l D M N)
    (u : Input (slot L w x t X H l D M N J) d0) (i : ℕ) (hi : 2 ≤ i) (lo : i ≤ 16) :
    PackT.Correct (slot L w x t X H l D M N J) (L i) (lab d0 i) := by
  let σ := slot L w x t X H l D M N J
  have nz : basis σ ≠ 0 := mul_ne_zero e.nw e.nb
  have na := e.na
  have nb := e.nb
  interval_cases i
  · have p := run_correct (τ:=σ) nz u (.div (.mul (.neg (.lit 1)) (.pow (.atom 0) 2)) (.atom 2))
    change PackT.Correct σ (((-1)*((w 0)^2))/(L 3)) _ at p
    have q : L 2=(((-1)*((w 0)^2))/(L 3)) := by
      rw [e.sq]
      field_simp
    rw [q];exact p
  · have p := run_correct (τ:=σ) nz u (.atom 2)
    change PackT.Correct σ (L 3) _ at p
    have q : L 3=(L 3) := by
      rfl
    rw [q];exact p
  · have p := run_correct (τ:=σ) nz u (.div (.atom 4) (.atom 2))
    change PackT.Correct σ ((l)/(L 3)) _ at p
    have q : L 4=((l)/(L 3)) := by
      rw [← g.lam]
      field_simp
    rw [q];exact p
  · have p := run_correct (τ:=σ) nz u (.div (.atom 3) (.atom 2))
    change PackT.Correct σ ((H)/(L 3)) _ at p
    have q : L 5=((H)/(L 3)) := by
      rw [← g.k]
      field_simp
    rw [q];exact p
  · have p := run_correct (τ:=σ) nz u (.div (.add (.neg (.lit 2)) (.add (.atom 4) (.atom 1))) (.lit 2))
    change PackT.Correct σ (((-((2:ℕ):F))+((l)+(X)))/((2:ℕ):F)) _ at p
    have q : L 6=(((-((2:ℕ):F))+((l)+(X)))/((2:ℕ):F)) := by
      push_cast
      rw [g.p]
      ring
    rw [q];exact p
  · have p := run_correct (τ:=σ) nz u (.lit 0)
    change PackT.Correct σ 0 _ at p
    have q : L 7=0 := by
      rw [g.q]
    rw [q];exact p
  · have p := run_correct (τ:=σ) nz u (.div (.mul (.pow (.atom 0) 2) (.add (.lit 4) (.add (.mul (.neg (.lit 1)) (.atom 4)) (.mul (.neg (.lit 1)) (.atom 1))))) (.mul (.lit 2) (.pow (.atom 2) 2)))
    change PackT.Correct σ ((((w 0)^2)*(((4:ℕ):F)+(((-1)*(l))+((-1)*(X)))))/(((2:ℕ):F)*((L 3)^2))) _ at p
    have q : L 8=((((w 0)^2)*(((4:ℕ):F)+(((-1)*(l))+((-1)*(X)))))/(((2:ℕ):F)*((L 3)^2))) := by
      push_cast
      rw [e.sq]
      have z := g.r
      field_simp at z
      field_simp
      linear_combination (norm := ring) (L 3)*z
    rw [q];exact p
  · have p := run_correct (τ:=σ) nz u (.div (.add (.add (.lit 10) (.mul (.lit 2) (.atom 3))) (.add (.mul (.neg (.lit 4)) (.atom 8)) (.add (.mul (.neg (.lit 4)) (.atom 4)) (.mul (.neg (.lit 3)) (.atom 1))))) (.lit 4))
    change PackT.Correct σ (((((10:ℕ):F)+(((2:ℕ):F)*(H)))+(((-((4:ℕ):F))*(L 3*L 11/L 2))+(((-((4:ℕ):F))*(l))+((-((3:ℕ):F))*(X)))))/((4:ℕ):F)) _ at p
    have q : L 9=(((((10:ℕ):F)+(((2:ℕ):F)*(H)))+(((-((4:ℕ):F))*(L 3*L 11/L 2))+(((-((4:ℕ):F))*(l))+((-((3:ℕ):F))*(X)))))/((4:ℕ):F)) := by
      push_cast
      rw [g.m0]
      ring
    rw [q];exact p
  · have p := run_correct (τ:=σ) nz u (.atom 9)
    change PackT.Correct σ (L 10) _ at p
    have q : L 10=(L 10) := by
      rfl
    rw [q];exact p
  · have p := run_correct (τ:=σ) nz u (.div (.mul (.neg (.lit 1)) (.mul (.pow (.atom 0) 2) (.atom 8))) (.pow (.atom 2) 2))
    change PackT.Correct σ (((-1)*(((w 0)^2)*(L 3*L 11/L 2)))/((L 3)^2)) _ at p
    have q : L 11=(((-1)*(((w 0)^2)*(L 3*L 11/L 2)))/((L 3)^2)) := by
      rw [e.sq]
      field_simp;ring
    rw [q];exact p
  · have p := run_correct (τ:=σ) nz u (.div (.add (.add (.lit 104) (.add (.mul (.lit 12) (.atom 5)) (.mul (.lit 12) (.atom 3)))) (.add (.mul (.neg (.lit 36)) (.atom 4)) (.add (.mul (.neg (.lit 24)) (.atom 8)) (.mul (.neg (.lit 27)) (.atom 1))))) (.lit 12))
    change PackT.Correct σ (((((104:ℕ):F)+((((12:ℕ):F)*(D))+(((12:ℕ):F)*(H))))+(((-((36:ℕ):F))*(l))+(((-((24:ℕ):F))*(L 3*L 11/L 2))+((-((27:ℕ):F))*(X)))))/((12:ℕ):F)) _ at p
    have q : L 12=(((((104:ℕ):F)+((((12:ℕ):F)*(D))+(((12:ℕ):F)*(H))))+(((-((36:ℕ):F))*(l))+(((-((24:ℕ):F))*(L 3*L 11/L 2))+((-((27:ℕ):F))*(X)))))/((12:ℕ):F)) := by
      push_cast
      rw [g.f0]
      ring
    rw [q];exact p
  · have p := run_correct (τ:=σ) nz u (.add (.atom 10) (.mul (.lit 3) (.atom 9)))
    change PackT.Correct σ ((L 3*L 15/L 2)+(((3:ℕ):F)*(L 10))) _ at p
    have q : L 13=((L 3*L 15/L 2)+(((3:ℕ):F)*(L 10))) := by
      push_cast
      rw [g.f1]
      ring
    rw [q];exact p
  · have p := run_correct (τ:=σ) nz u (.div (.add (.mul (.neg (.lit 1)) (.mul (.pow (.atom 0) 2) (.atom 5))) (.mul (.neg (.lit 4)) (.mul (.pow (.atom 0) 2) (.atom 8)))) (.pow (.atom 2) 2))
    change PackT.Correct σ ((((-1)*(((w 0)^2)*(D)))+((-((4:ℕ):F))*(((w 0)^2)*(L 3*L 11/L 2))))/((L 3)^2)) _ at p
    have q : L 14=((((-1)*(((w 0)^2)*(D)))+((-((4:ℕ):F))*(((w 0)^2)*(L 3*L 11/L 2))))/((L 3)^2)) := by
      push_cast
      rw [e.sq]
      have z := g.f2
      field_simp at z
      field_simp
      linear_combination (norm := ring) (L 3*L 2)*z
    rw [q];exact p
  · have p := run_correct (τ:=σ) nz u (.div (.mul (.neg (.lit 1)) (.mul (.pow (.atom 0) 2) (.atom 10))) (.pow (.atom 2) 2))
    change PackT.Correct σ (((-1)*(((w 0)^2)*(L 3*L 15/L 2)))/((L 3)^2)) _ at p
    have q : L 15=(((-1)*(((w 0)^2)*(L 3*L 15/L 2)))/((L 3)^2)) := by
      rw [e.sq]
      field_simp;ring
    rw [q];exact p
  · have p := run_correct (τ:=σ) nz u (.div (.atom 7) (.pow (.atom 2) 2))
    change PackT.Correct σ ((N)/((L 3)^2)) _ at p
    have q : L 16=((N)/((L 3)^2)) := by
      rw [← g.n]
      field_simp
    rw [q];exact p

theorem placeW_ok (e : Slow0bc.Laws L w x t)
    (u : Input (slot L w x t X H l D M N J) d0) :
    Fit (slot L w x t X H l D M N J) w (placeW d0) := by
  let σ := slot L w x t X H l D M N J
  have nz : basis σ ≠ 0 := mul_ne_zero e.nw e.nb
  have nw := e.nw
  have nb := e.nb
  intro i
  by_cases h : i ≤ 4
  · interval_cases i
    · have p := run_correct (τ:=σ) nz u (.atom 0)
      change PackT.Correct σ (w 0) _ at p
      have q : w 0=(w 0) := by
        rfl
      rw [q];exact p
    · have p := run_correct (τ:=σ) nz u (.div (.mul (.atom 0) (.atom 12)) (.pow (.atom 2) 2))
      change PackT.Correct σ (((w 0)*(L 3^2*w 1/w 0))/((L 3)^2)) _ at p
      have q : w 1=(((w 0)*(L 3^2*w 1/w 0))/((L 3)^2)) := by
        field_simp
      rw [q];exact p
    · have p := run_correct (τ:=σ) nz u (.div (.mul (.atom 0) (.atom 13)) (.pow (.atom 2) 4))
      change PackT.Correct σ (((w 0)*(L 3^4*w 2/w 0))/((L 3)^4)) _ at p
      have q : w 2=(((w 0)*(L 3^4*w 2/w 0))/((L 3)^4)) := by
        field_simp
      rw [q];exact p
    · have p := run_correct (τ:=σ) nz u (.div (.mul (.atom 0) (.atom 14)) (.pow (.atom 2) 6))
      change PackT.Correct σ (((w 0)*(L 3^6*w 3/w 0))/((L 3)^6)) _ at p
      have q : w 3=(((w 0)*(L 3^6*w 3/w 0))/((L 3)^6)) := by
        field_simp
      rw [q];exact p
    · have p := run_correct (τ:=σ) nz u (.div (.mul (.atom 0) (.atom 15)) (.pow (.atom 2) 8))
      change PackT.Correct σ (((w 0)*(L 3^8*w 4/w 0))/((L 3)^8)) _ at p
      have q : w 4=(((w 0)*(L 3^8*w 4/w 0))/((L 3)^8)) := by
        field_simp
      rw [q];exact p
  rw [placeW]
  split_ifs <;> first | omega | intro b;exact False.elim (Bool.false_ne_true b)

theorem placeX_ok (e : Slow0bc.Laws L w x t)
    (u : Input (slot L w x t X H l D M N J) d0) :
    Fit (slot L w x t X H l D M N J) x (placeX d0) := by
  let σ := slot L w x t X H l D M N J
  have nz : basis σ ≠ 0 := mul_ne_zero e.nw e.nb
  have nw := e.nw
  have nb := e.nb
  intro i
  by_cases h : i ≤ 4
  · interval_cases i
    · have p := run_correct (τ:=σ) nz u (.div (.atom 0) (.lit 2))
      change PackT.Correct σ ((w 0)/((2:ℕ):F)) _ at p
      have q : x 0=((w 0)/((2:ℕ):F)) := by
        push_cast
        linear_combination e.hx/2
      rw [q];exact p
    · have p := run_correct (τ:=σ) nz u (.div (.mul (.atom 0) (.atom 16)) (.pow (.atom 2) 2))
      change PackT.Correct σ (((w 0)*(L 3^2*x 1/w 0))/((L 3)^2)) _ at p
      have q : x 1=(((w 0)*(L 3^2*x 1/w 0))/((L 3)^2)) := by
        field_simp
      rw [q];exact p
    · have p := run_correct (τ:=σ) nz u (.div (.mul (.atom 0) (.atom 17)) (.pow (.atom 2) 4))
      change PackT.Correct σ (((w 0)*(L 3^4*x 2/w 0))/((L 3)^4)) _ at p
      have q : x 2=(((w 0)*(L 3^4*x 2/w 0))/((L 3)^4)) := by
        field_simp
      rw [q];exact p
    · have p := run_correct (τ:=σ) nz u (.div (.mul (.atom 0) (.atom 18)) (.pow (.atom 2) 6))
      change PackT.Correct σ (((w 0)*(L 3^6*x 3/w 0))/((L 3)^6)) _ at p
      have q : x 3=(((w 0)*(L 3^6*x 3/w 0))/((L 3)^6)) := by
        field_simp
      rw [q];exact p
    · have p := run_correct (τ:=σ) nz u (.div (.mul (.atom 0) (.atom 19)) (.pow (.atom 2) 8))
      change PackT.Correct σ (((w 0)*(L 3^8*x 4/w 0))/((L 3)^8)) _ at p
      have q : x 4=(((w 0)*(L 3^8*x 4/w 0))/((L 3)^8)) := by
        field_simp
      rw [q];exact p
  rw [placeX]
  split_ifs <;> first | omega | intro b;exact False.elim (Bool.false_ne_true b)

theorem placeT_ok (e : Slow0bc.Laws L w x t)
    (u : Input (slot L w x t X H l D M N J) d0) :
    Fit (slot L w x t X H l D M N J) t (placeT d0) := by
  let σ := slot L w x t X H l D M N J
  have nz : basis σ ≠ 0 := mul_ne_zero e.nw e.nb
  have nw := e.nw
  have nb := e.nb
  intro i
  by_cases h : i ≤ 4
  · interval_cases i
    · have p := run_correct (τ:=σ) nz u (.div (.atom 11) (.atom 2))
      change PackT.Correct σ ((L 3*t 0)/(L 3)) _ at p
      have q : t 0=((L 3*t 0)/(L 3)) := by
        field_simp
      rw [q];exact p
    · have p := run_correct (τ:=σ) nz u (.div (.atom 20) (.pow (.atom 2) 3))
      change PackT.Correct σ ((L 3^3*t 1)/((L 3)^3)) _ at p
      have q : t 1=((L 3^3*t 1)/((L 3)^3)) := by
        field_simp
      rw [q];exact p
    · have p := run_correct (τ:=σ) nz u (.div (.atom 21) (.pow (.atom 2) 5))
      change PackT.Correct σ ((L 3^5*t 2)/((L 3)^5)) _ at p
      have q : t 2=((L 3^5*t 2)/((L 3)^5)) := by
        field_simp
      rw [q];exact p
    · have p := run_correct (τ:=σ) nz u (.div (.atom 22) (.pow (.atom 2) 7))
      change PackT.Correct σ ((L 3^7*t 3)/((L 3)^7)) _ at p
      have q : t 3=((L 3^7*t 3)/((L 3)^7)) := by
        field_simp
      rw [q];exact p
    · have p := run_correct (τ:=σ) nz u (.div (.atom 23) (.pow (.atom 2) 9))
      change PackT.Correct σ ((L 3^9*t 4)/((L 3)^9)) _ at p
      have q : t 4=((L 3^9*t 4)/((L 3)^9)) := by
        field_simp
      rw [q];exact p
  rw [placeT]
  split_ifs <;> first | omega | intro b;exact False.elim (Bool.false_ne_true b)

end CommonTT
end QSR.Integration.Ord.AxisField.Lower
