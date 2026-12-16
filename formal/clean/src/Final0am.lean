import Bind0am
noncomputable section
namespace QSR.Integration.LiveSx.StepGp.UpperGr
open QSR.Target QSR.LocalJet QSR.Physical QSR.Projection QSR.Projection.Gauged
open QSR.Projection.Gauged.Taylor
open Ord.Lead.Perm.Body (Jets)
open Ord.Lead.Perm.Body.Step (Tape)
open Ord.AxisField.Lower.PackT Rings
set_option maxHeartbeats 20000000
set_option maxRecDepth 25000
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {r : Remaining} {l : Fin 5 → ℝ} {t : Tape (m.params r) l}
  {α : ℝ} {F V Z : m.interval → Jets} {C : ℝ}

open Seeds

theorem seed (g : Rings m r C) (meas : Measured m r) (q : r.p₂ 1=0)
    (d : r.p₂ 0-m.b*r.p₂ 2/m.a=1) : ∃ h : Job, Initial h := by
  obtain ⟨l,t,α,F,V,Z,rec⟩ := meas
  refine ⟨work g rec, ?_⟩
  exact {
    hflux10 := has_flux10 g rec
    hpos100 := has_pos100 g rec
    hk := has_k g rec
    hpos101 := has_pos101 g rec
    hflux20 := has_flux20 g rec d
    hradial20 := has_radial20 g rec
    hb := has_b g rec
    hpos110 := has_pos110 g rec
    htau := has_tau g rec
    hpos102 := has_pos102 g rec
    hpos111 := has_pos111 g rec
    hpos112 := has_pos112 g rec
    hik := has_ik g rec
    hradial21 := has_radial21 g rec
    hflux11 := has_flux11 g rec
    ha := has_a g rec
    hlongitudinal20 := assigned g (coeff t α) 10 (by decide) (by decide +kernel)
    hmass10 := has_mass10 g rec
    hmass20 := assigned g (coeff t α) 11 (by decide) (by decide +kernel)
    hflux21 := has_flux21 g rec q
    hradial22 := has_radial22 g rec
    hlongitudinal21 := assigned g (coeff t α) 12 (by decide) (by decide +kernel)
    hmass11 := has_mass11 g rec
    hmass21 := assigned g (coeff t α) 13 (by decide) (by decide +kernel)
    hia := has_ia g rec
    hkS := has_kS g rec
    hflux22 := has_flux22 g rec
    hlongitudinal22 := assigned g (coeff t α) 14 (by decide) (by decide +kernel)
    hmass22 := assigned g (coeff t α) 15 (by decide) (by decide +kernel)
    hrot21 := has_rot21 g rec
    hradial30 := assigned g (coeff t α) 16 (by decide) (by decide +kernel)
    hflux30 := assigned g (coeff t α) 17 (by decide) (by decide +kernel)
    hradial31 := assigned g (coeff t α) 18 (by decide) (by decide +kernel)
    hlongitudinal30 := assigned g (coeff t α) 19 (by decide) (by decide +kernel)
    hflux31 := assigned g (coeff t α) 20 (by decide) (by decide +kernel)
    hradial32 := assigned g (coeff t α) 21 (by decide) (by decide +kernel)
    hlongitudinal31 := assigned g (coeff t α) 22 (by decide) (by decide +kernel)
    hflux32 := assigned g (coeff t α) 23 (by decide) (by decide +kernel)
    hradial33 := assigned g (coeff t α) 24 (by decide) (by decide +kernel)
    hlongitudinal32 := assigned g (coeff t α) 25 (by decide) (by decide +kernel)
    hflux33 := assigned g (coeff t α) 26 (by decide) (by decide +kernel)
    hlongitudinal33 := assigned g (coeff t α) 27 (by decide) (by decide +kernel)
    hmass32 := assigned g (coeff t α) 28 (by decide) (by decide +kernel)
    hmass31 := assigned g (coeff t α) 29 (by decide) (by decide +kernel)
    hrot31 := assigned g (coeff t α) 30 (by decide) (by decide +kernel)
    hmass30 := assigned g (coeff t α) 31 (by decide) (by decide +kernel)
    hrot30 := slack g (coeff t α) (target t α 3 0)
    hmass33 := assigned g (coeff t α) 32 (by decide) (by decide +kernel)
    hrot32 := slack g (coeff t α) (target t α 3 2)
    hradial40 := assigned g (coeff t α) 33 (by decide) (by decide +kernel)
    hflux40 := assigned g (coeff t α) 34 (by decide) (by decide +kernel)
    hradial41 := assigned g (coeff t α) 35 (by decide) (by decide +kernel)
    hlongitudinal40 := assigned g (coeff t α) 36 (by decide) (by decide +kernel)
    hflux41 := assigned g (coeff t α) 37 (by decide) (by decide +kernel)
    hradial42 := assigned g (coeff t α) 38 (by decide) (by decide +kernel)
    hlongitudinal41 := assigned g (coeff t α) 39 (by decide) (by decide +kernel)
    hflux42 := assigned g (coeff t α) 40 (by decide) (by decide +kernel)
    hradial43 := assigned g (coeff t α) 41 (by decide) (by decide +kernel)
    hlongitudinal42 := assigned g (coeff t α) 42 (by decide) (by decide +kernel)
    hflux43 := assigned g (coeff t α) 43 (by decide) (by decide +kernel)
    hradial44 := assigned g (coeff t α) 44 (by decide) (by decide +kernel)
    hlongitudinal43 := assigned g (coeff t α) 45 (by decide) (by decide +kernel)
    hmass42 := slack g (coeff t α) (t.U 4 2)
    hmass41 := slack g (coeff t α) (t.U 4 1)
    hrot41 := slack g (coeff t α) (target t α 4 1)
    hmass40 := slack g (coeff t α) (t.U 4 0)
    hrot40 := slack g (coeff t α) (target t α 4 0)
    hflux44 := assigned g (coeff t α) 46 (by decide) (by decide +kernel)
    hlongitudinal44 := assigned g (coeff t α) 47 (by decide) (by decide +kernel)
    hmass43 := slack g (coeff t α) (t.U 4 3)
    hrot42 := slack g (coeff t α) (target t α 4 2)
    hmass44 := slack g (coeff t α) (t.U 4 4)
    hrot43 := slack g (coeff t α) (target t α 4 3)
    hradial52 := slack g (coeff t α) (rad t 5 2)
    hflux52 := slack g (coeff t α) (t.W 5 2)
    hradial53 := slack g (coeff t α) (rad t 5 3)
    hradial51 := slack g (coeff t α) (rad t 5 1)
    hlongitudinal52 := slack g (coeff t α) (lon t 5 2)
    hflux51 := slack g (coeff t α) (t.W 5 1)
    hradial50 := slack g (coeff t α) (rad t 5 0)
    hlongitudinal51 := slack g (coeff t α) (lon t 5 1)
    hflux53 := slack g (coeff t α) (t.W 5 3)
    hradial54 := slack g (coeff t α) (rad t 5 4)
    hlongitudinal53 := slack g (coeff t α) (lon t 5 3)
    hflux54 := slack g (coeff t α) (t.W 5 4)
    hradial55 := slack g (coeff t α) (rad t 5 5)
    hlongitudinal54 := slack g (coeff t α) (lon t 5 4)
    hmass53 := slack g (coeff t α) (t.U 5 3)
    hflux50 := slack g (coeff t α) (t.W 5 0)
    hlongitudinal50 := slack g (coeff t α) (lon t 5 0)
    hmass52 := slack g (coeff t α) (t.U 5 2)
    hrot52 := slack g (coeff t α) (target t α 5 2)
    hflux55 := slack g (coeff t α) (t.W 5 5)
    hlongitudinal55 := slack g (coeff t α) (lon t 5 5)
    hmass55 := slack g (coeff t α) (t.U 5 5)
    hmass54 := slack g (coeff t α) (t.U 5 4)
    hrot54 := slack g (coeff t α) (target t α 5 4)
  }

end QSR.Integration.LiveSx.StepGp.UpperGr
