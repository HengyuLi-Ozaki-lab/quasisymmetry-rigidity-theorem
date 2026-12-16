import Assembly27

/-! Third-degree curl in a differential field. Here v i is the coefficient
of Y^(i+1), with the coefficient of Y^0 stored separately as h. The
remainders E and Y0 use only the tail of the binormal polynomial. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Cubic
open QSR.Projection
set_option maxHeartbeats 1400000

variable {F : Type} [Field F] [CharZero F] [Algebra ℂ F]
  (d : Derivation ℂ F F) (fr : Frame F Unit) (g : Lower F Unit 3) (p : Position F Unit 3)

/-- Pairing at Y^(i+1). -/
noncomputable def tailPair (p : Position F Unit 3) (i : Fin 3) (c : F × F × F) : F :=
  c.1 * p.t i.succ () + c.2.1 * p.u i.succ () + c.2.2 * p.v i ()

noncomputable def M := fr.k () * p.v 0 () - p.u 2 () / fr.k () - fr.k () * fr.S () * p.v 1 ()

noncomputable def Y := fr.k () * p.v 1 () - 3*p.u 3 () / fr.k () - 3*fr.k () * fr.S () * p.v 2 ()

noncomputable def E :=
  g.rot 1 () / 2 +
  fr.k () * (fr.τ () * p.u 1 () + 2*fr.b * p.v 1 ()) - tailPair p 0 (fr.BY ()) +
  tailPair p 1 (fr.BX ()) -
  (fr.k () * p.t 2 () - fr.τ () * p.v 1 () + 3*fr.b*p.u 3 () - 2*fr.a*p.u 1 ()) / fr.k () -
  fr.k () * fr.S () * (fr.τ () * p.u 2 () + 3*fr.b*p.v 2 () - 2*fr.a*p.v 0 ()) -
  d (fr.k ()) * p.v 0 () - p.u 2 () * d (fr.k ()) / fr.k ()^2 +
  (d (fr.k ()) * fr.S () + fr.k () * d (fr.S ())) * p.v 1 ()

noncomputable def Y0 :=
  g.rot 2 () +
  fr.k () * (fr.τ () * p.u 2 () + 3*fr.b*p.v 2 () - 2*fr.a*p.v 0 ()) - tailPair p 1 (fr.BY ()) +
  3 * (tailPair p 2 (fr.BX ()) -
    (fr.k () * p.t 3 () - fr.τ () * p.v 2 () - fr.a*p.u 2 ()) / fr.k () -
    fr.k () * fr.S () * (fr.τ () * p.u 3 () - fr.a*p.v 1 ())) -
  d (fr.k ()) * p.v 1 () - 3*p.u 3 () * d (fr.k ()) / fr.k ()^2 +
  3 * (d (fr.k ()) * fr.S () + fr.k () * d (fr.S ())) * p.v 2 ()

noncomputable def X0 :=
  g.rot 0 () +
  3 * (fr.k () * (fr.τ () * p.u 0 () + fr.b * p.v 0 ()) -
    ((fr.BY ()).1 * p.t 0 () + (fr.BY ()).2.1 * p.u 0 () + (fr.BY ()).2.2 * p.h ())) +
  tailPair p 0 (fr.BX ()) -
  (d (p.u 1 ()) + fr.k () * p.t 1 () - fr.τ () * p.v 0 () +
    2*fr.b*p.u 2 () - 3*fr.a*p.u 0 ()) / fr.k () -
  fr.k () * fr.S () * (d (p.v 0 ()) + fr.τ () * p.u 1 () +
    2*fr.b * p.v 1 () - 3*fr.a*p.h ()) - 3*d (fr.k ()) * p.h ()

theorem mixed (df : ∀ w, fr.D w () = d (w ())) (hk : fr.k () ≠ 0) :
    curlRow fr g p 1 () = 2 * (d (M fr p) + E d fr g p - 3*fr.a*fr.k ()*p.h ()) := by
  rw [M,map_sub,map_sub,deriv_div d _ _ hk]
  simp only [Derivation.leibniz,smul_eq_mul]
  norm_num [curlRow,binormal,normal,pairing,spin,vCoeff,atY,df,E,tailPair]
  field_simp
  ring!

omit [CharZero F] in
theorem y_row (df : ∀ w, fr.D w () = d (w ())) (hk : fr.k () ≠ 0) :
    curlRow fr g p 2 () = d (Y fr p) + Y0 d fr g p := by
  have d3 : d 3 = 0 := by simpa only [map_ofNat] using d.map_algebraMap (3:ℂ)
  rw [Y,map_sub,map_sub,deriv_div d _ _ hk]
  simp only [Derivation.leibniz,smul_eq_mul,d3]
  norm_num [curlRow,binormal,normal,pairing,spin,vCoeff,atY,df,Y0,tailPair]
  field_simp
  ring!

theorem x_row (df : ∀ w, fr.D w () = d (w ())) (ha : fr.a ≠ 0) (da : d fr.a = 0)
    (hm : 3*fr.a*fr.k ()*p.h () = d (M fr p) + E d fr g p) :
    curlRow fr g p 0 () = (d (d (M fr p)) + d (E d fr g p))/fr.a + X0 d fr g p := by
  have d3 : d 3 = 0 := by simpa only [map_ofNat] using d.map_algebraMap (3:ℂ)
  rw [←Derivation.map_add,←hm]
  simp only [Derivation.leibniz,smul_eq_mul,d3,da]
  norm_num [curlRow,binormal,normal,pairing,spin,vCoeff,atY,df,X0,tailPair]
  field_simp
  ring!

theorem rows (df : ∀ w, fr.D w () = d (w ())) (hk : fr.k () ≠ 0) (ha : fr.a ≠ 0) (da : d fr.a = 0) :
    let p := solve fr g
    3*fr.a*fr.k ()*p.h () = d (M fr p) + E d fr g p ∧
    curlRow fr g p 0 () = (d (d (M fr p)) + d (E d fr g p))/fr.a + X0 d fr g p ∧
    curlRow fr g p 2 () = d (Y fr p) + Y0 d fr g p := by
  have z := (solve_projected fr g (by decide) ha (fun _ => hk)).2.2.2 ()
  rw [mixed d fr g _ df hk] at z
  have hm := (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left two_ne_zero)).symm
  exact ⟨hm,x_row d fr g _ df ha da hm,y_row d fr g _ df hk⟩

end QSR.Integration.Ord.AxisField.Cubic
