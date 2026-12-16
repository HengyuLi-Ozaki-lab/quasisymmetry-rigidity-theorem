import LedgerGq
noncomputable section
namespace QSR.Integration.LiveSx.StepGp.UpperGr
open QSR.Target QSR.LocalJet Ord.AxisField.Lower.PackT
set_option maxHeartbeats 1100000000
set_option maxRecDepth 240000
set_option synthInstance.maxHeartbeats 260000
noncomputable def zflux10 : Node := ⟨(.flux 1 0), ⟨0,-100,(.lit 1),(.lit 0)⟩⟩
noncomputable def zpos100 : Node := ⟨(.pos 1 0 0), ⟨-100,-100,(.lit 0),(.lit 0)⟩⟩
noncomputable def zk : Node := ⟨(.k), ⟨1,-100,(.atom 0),(.lit 0)⟩⟩
noncomputable def zpos101 : Node := ⟨(.pos 1 0 1), ⟨-1,-100,((Data.atom 0).inverse),(.lit 0)⟩⟩
noncomputable def zflux20 : Node := ⟨(.flux 2 0), ⟨0,-100,((Data.atom 10).plus ((Data.lit 1).plus (((Data.atom 4).mul (.atom 8)).mul (Data.atom 2).inverse))),(.lit 0)⟩⟩
noncomputable def zradial20 : Node := ⟨(.radial 2 0), ⟨-100,-100,(.lit 0),(.lit 0)⟩⟩
noncomputable def zb : Node := ⟨(.b), ⟨0,-100,(.atom 4),(.lit 0)⟩⟩
noncomputable def zpos110 : Node := ⟨(.pos 1 1 0), ⟨-100,-100,(.lit 0),(.lit 0)⟩⟩
noncomputable def ztau : Node := ⟨(.tau), ⟨0,-100,((((Data.atom 5).mul (Data.lit 2).inverse).plus (((Data.atom 3).mul (Data.atom 2).inverse).mul (Data.lit 4).inverse).neg).plus ((((Data.atom 2).mul ((Data.atom 0).inverse.power 2)).mul (Data.lit 2).inverse).neg)),(.lit 0)⟩⟩
noncomputable def zpos102 : Node := ⟨(.pos 1 0 2), ⟨1,-100,(.lit 0),((Data.atom 0).mul ((Data.atom 2).inverse))⟩⟩
noncomputable def zpos111 : Node := ⟨(.pos 1 1 1), ⟨-100,-100,(.lit 0),(.lit 0)⟩⟩
noncomputable def zpos112 : Node := ⟨(.pos 1 1 2), ⟨1,-100,(.atom 0),(.lit 0)⟩⟩
noncomputable def zik : Node := ⟨(.ik), ⟨-1,-100,((Data.atom 0).inverse),(.lit 0)⟩⟩
noncomputable def zradial21 : Node := ⟨(.radial 2 1), ⟨-100,-100,(.lit 0),(.lit 0)⟩⟩
noncomputable def zflux11 : Node := ⟨(.flux 1 1), ⟨-100,-100,(.lit 0),(.lit 0)⟩⟩
noncomputable def za : Node := ⟨(.a), ⟨0,-100,(.atom 2),(.lit 0)⟩⟩
noncomputable def zlongitudinal20 : Node := ⟨(.longitudinal 2 0), ⟨0,-100,(.atom 10),(.lit 0)⟩⟩
noncomputable def zmass10 : Node := ⟨(.mass 1 0), ⟨0,-100,((Data.lit 1).neg),(.lit 0)⟩⟩
noncomputable def zmass20 : Node := ⟨(.mass 2 0), ⟨0,-100,(.atom 11),(.lit 0)⟩⟩
noncomputable def zflux21 : Node := ⟨(.flux 2 1), ⟨0,-100,(.atom 12),(.lit 0)⟩⟩
noncomputable def zradial22 : Node := ⟨(.radial 2 2), ⟨-100,-100,(.lit 0),(.lit 0)⟩⟩
noncomputable def zlongitudinal21 : Node := ⟨(.longitudinal 2 1), ⟨0,-100,(.atom 12),(.lit 0)⟩⟩
noncomputable def zmass11 : Node := ⟨(.mass 1 1), ⟨-100,-100,(.lit 0),(.lit 0)⟩⟩
noncomputable def zmass21 : Node := ⟨(.mass 2 1), ⟨0,-100,(.atom 13),(.lit 0)⟩⟩
noncomputable def zia : Node := ⟨(.ia), ⟨0,-100,((Data.atom 2).inverse),(.lit 0)⟩⟩
noncomputable def zkS : Node := ⟨(.kS), ⟨1,-100,(.lit 0),((Data.atom 0).mul ((Data.atom 2).inverse))⟩⟩
noncomputable def zflux22 : Node := ⟨(.flux 2 2), ⟨0,-100,((Data.atom 14).plus (.atom 8)),(.lit 0)⟩⟩
noncomputable def zlongitudinal22 : Node := ⟨(.longitudinal 2 2), ⟨0,-100,(.atom 14),(.lit 0)⟩⟩
noncomputable def zmass22 : Node := ⟨(.mass 2 2), ⟨0,-100,(.atom 15),(.lit 0)⟩⟩
noncomputable def zrot21 : Node := ⟨(.rot 2 1), ⟨-100,-100,(.lit 0),(.lit 0)⟩⟩
noncomputable def zradial30 : Node := ⟨(.radial 3 0), ⟨0,-100,(.atom 16),(.lit 0)⟩⟩
noncomputable def zflux30 : Node := ⟨(.flux 3 0), ⟨0,-100,(.atom 17),(.lit 0)⟩⟩
noncomputable def zradial31 : Node := ⟨(.radial 3 1), ⟨0,-100,(.atom 18),(.lit 0)⟩⟩
noncomputable def zlongitudinal30 : Node := ⟨(.longitudinal 3 0), ⟨0,-100,(.atom 19),(.lit 0)⟩⟩
noncomputable def zflux31 : Node := ⟨(.flux 3 1), ⟨0,-100,(.atom 20),(.lit 0)⟩⟩
noncomputable def zradial32 : Node := ⟨(.radial 3 2), ⟨0,-100,(.atom 21),(.lit 0)⟩⟩
noncomputable def zlongitudinal31 : Node := ⟨(.longitudinal 3 1), ⟨0,-100,(.atom 22),(.lit 0)⟩⟩
noncomputable def zflux32 : Node := ⟨(.flux 3 2), ⟨0,-100,(.atom 23),(.lit 0)⟩⟩
noncomputable def zradial33 : Node := ⟨(.radial 3 3), ⟨0,-100,(.atom 24),(.lit 0)⟩⟩
noncomputable def zlongitudinal32 : Node := ⟨(.longitudinal 3 2), ⟨0,-100,(.atom 25),(.lit 0)⟩⟩
noncomputable def zflux33 : Node := ⟨(.flux 3 3), ⟨0,-100,(.atom 26),(.lit 0)⟩⟩
noncomputable def zlongitudinal33 : Node := ⟨(.longitudinal 3 3), ⟨0,-100,(.atom 27),(.lit 0)⟩⟩
noncomputable def zmass32 : Node := ⟨(.mass 3 2), ⟨0,-100,(.atom 28),(.lit 0)⟩⟩
noncomputable def zmass31 : Node := ⟨(.mass 3 1), ⟨0,-100,(.atom 29),(.lit 0)⟩⟩
noncomputable def zrot31 : Node := ⟨(.rot 3 1), ⟨0,-100,(.atom 30),(.lit 0)⟩⟩
noncomputable def zmass30 : Node := ⟨(.mass 3 0), ⟨0,-100,(.atom 31),(.lit 0)⟩⟩
noncomputable def zrot30 : Node := ⟨(.rot 3 0), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zmass33 : Node := ⟨(.mass 3 3), ⟨0,-100,(.atom 32),(.lit 0)⟩⟩
noncomputable def zrot32 : Node := ⟨(.rot 3 2), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zradial40 : Node := ⟨(.radial 4 0), ⟨0,-100,(.atom 33),(.lit 0)⟩⟩
noncomputable def zflux40 : Node := ⟨(.flux 4 0), ⟨0,-100,(.atom 34),(.lit 0)⟩⟩
noncomputable def zradial41 : Node := ⟨(.radial 4 1), ⟨0,-100,(.atom 35),(.lit 0)⟩⟩
noncomputable def zlongitudinal40 : Node := ⟨(.longitudinal 4 0), ⟨0,-100,(.atom 36),(.lit 0)⟩⟩
noncomputable def zflux41 : Node := ⟨(.flux 4 1), ⟨0,-100,(.atom 37),(.lit 0)⟩⟩
noncomputable def zradial42 : Node := ⟨(.radial 4 2), ⟨0,-100,(.atom 38),(.lit 0)⟩⟩
noncomputable def zlongitudinal41 : Node := ⟨(.longitudinal 4 1), ⟨0,-100,(.atom 39),(.lit 0)⟩⟩
noncomputable def zflux42 : Node := ⟨(.flux 4 2), ⟨0,-100,(.atom 40),(.lit 0)⟩⟩
noncomputable def zradial43 : Node := ⟨(.radial 4 3), ⟨0,-100,(.atom 41),(.lit 0)⟩⟩
noncomputable def zlongitudinal42 : Node := ⟨(.longitudinal 4 2), ⟨0,-100,(.atom 42),(.lit 0)⟩⟩
noncomputable def zflux43 : Node := ⟨(.flux 4 3), ⟨0,-100,(.atom 43),(.lit 0)⟩⟩
noncomputable def zradial44 : Node := ⟨(.radial 4 4), ⟨0,-100,(.atom 44),(.lit 0)⟩⟩
noncomputable def zlongitudinal43 : Node := ⟨(.longitudinal 4 3), ⟨0,-100,(.atom 45),(.lit 0)⟩⟩
noncomputable def zmass42 : Node := ⟨(.mass 4 2), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zmass41 : Node := ⟨(.mass 4 1), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zrot41 : Node := ⟨(.rot 4 1), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zmass40 : Node := ⟨(.mass 4 0), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zrot40 : Node := ⟨(.rot 4 0), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zflux44 : Node := ⟨(.flux 4 4), ⟨0,-100,(.atom 46),(.lit 0)⟩⟩
noncomputable def zlongitudinal44 : Node := ⟨(.longitudinal 4 4), ⟨0,-100,(.atom 47),(.lit 0)⟩⟩
noncomputable def zmass43 : Node := ⟨(.mass 4 3), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zrot42 : Node := ⟨(.rot 4 2), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zmass44 : Node := ⟨(.mass 4 4), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zrot43 : Node := ⟨(.rot 4 3), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zradial52 : Node := ⟨(.radial 5 2), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zflux52 : Node := ⟨(.flux 5 2), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zradial53 : Node := ⟨(.radial 5 3), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zradial51 : Node := ⟨(.radial 5 1), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zlongitudinal52 : Node := ⟨(.longitudinal 5 2), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zflux51 : Node := ⟨(.flux 5 1), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zradial50 : Node := ⟨(.radial 5 0), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zlongitudinal51 : Node := ⟨(.longitudinal 5 1), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zflux53 : Node := ⟨(.flux 5 3), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zradial54 : Node := ⟨(.radial 5 4), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zlongitudinal53 : Node := ⟨(.longitudinal 5 3), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zflux54 : Node := ⟨(.flux 5 4), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zradial55 : Node := ⟨(.radial 5 5), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zlongitudinal54 : Node := ⟨(.longitudinal 5 4), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zmass53 : Node := ⟨(.mass 5 3), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zflux50 : Node := ⟨(.flux 5 0), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zlongitudinal50 : Node := ⟨(.longitudinal 5 0), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zmass52 : Node := ⟨(.mass 5 2), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zrot52 : Node := ⟨(.rot 5 2), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zflux55 : Node := ⟨(.flux 5 5), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zlongitudinal55 : Node := ⟨(.longitudinal 5 5), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zmass55 : Node := ⟨(.mass 5 5), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zmass54 : Node := ⟨(.mass 5 4), ⟨0,0,(.lit 0),(.lit 0)⟩⟩
noncomputable def zrot54 : Node := ⟨(.rot 5 4), ⟨0,0,(.lit 0),(.lit 0)⟩⟩

structure Initial (h : Job) : Prop where
  hflux10 : h.Has zflux10
  hpos100 : h.Has zpos100
  hk : h.Has zk
  hpos101 : h.Has zpos101
  hflux20 : h.Has zflux20
  hradial20 : h.Has zradial20
  hb : h.Has zb
  hpos110 : h.Has zpos110
  htau : h.Has ztau
  hpos102 : h.Has zpos102
  hpos111 : h.Has zpos111
  hpos112 : h.Has zpos112
  hik : h.Has zik
  hradial21 : h.Has zradial21
  hflux11 : h.Has zflux11
  ha : h.Has za
  hlongitudinal20 : h.Has zlongitudinal20
  hmass10 : h.Has zmass10
  hmass20 : h.Has zmass20
  hflux21 : h.Has zflux21
  hradial22 : h.Has zradial22
  hlongitudinal21 : h.Has zlongitudinal21
  hmass11 : h.Has zmass11
  hmass21 : h.Has zmass21
  hia : h.Has zia
  hkS : h.Has zkS
  hflux22 : h.Has zflux22
  hlongitudinal22 : h.Has zlongitudinal22
  hmass22 : h.Has zmass22
  hrot21 : h.Has zrot21
  hradial30 : h.Has zradial30
  hflux30 : h.Has zflux30
  hradial31 : h.Has zradial31
  hlongitudinal30 : h.Has zlongitudinal30
  hflux31 : h.Has zflux31
  hradial32 : h.Has zradial32
  hlongitudinal31 : h.Has zlongitudinal31
  hflux32 : h.Has zflux32
  hradial33 : h.Has zradial33
  hlongitudinal32 : h.Has zlongitudinal32
  hflux33 : h.Has zflux33
  hlongitudinal33 : h.Has zlongitudinal33
  hmass32 : h.Has zmass32
  hmass31 : h.Has zmass31
  hrot31 : h.Has zrot31
  hmass30 : h.Has zmass30
  hrot30 : h.Has zrot30
  hmass33 : h.Has zmass33
  hrot32 : h.Has zrot32
  hradial40 : h.Has zradial40
  hflux40 : h.Has zflux40
  hradial41 : h.Has zradial41
  hlongitudinal40 : h.Has zlongitudinal40
  hflux41 : h.Has zflux41
  hradial42 : h.Has zradial42
  hlongitudinal41 : h.Has zlongitudinal41
  hflux42 : h.Has zflux42
  hradial43 : h.Has zradial43
  hlongitudinal42 : h.Has zlongitudinal42
  hflux43 : h.Has zflux43
  hradial44 : h.Has zradial44
  hlongitudinal43 : h.Has zlongitudinal43
  hmass42 : h.Has zmass42
  hmass41 : h.Has zmass41
  hrot41 : h.Has zrot41
  hmass40 : h.Has zmass40
  hrot40 : h.Has zrot40
  hflux44 : h.Has zflux44
  hlongitudinal44 : h.Has zlongitudinal44
  hmass43 : h.Has zmass43
  hrot42 : h.Has zrot42
  hmass44 : h.Has zmass44
  hrot43 : h.Has zrot43
  hradial52 : h.Has zradial52
  hflux52 : h.Has zflux52
  hradial53 : h.Has zradial53
  hradial51 : h.Has zradial51
  hlongitudinal52 : h.Has zlongitudinal52
  hflux51 : h.Has zflux51
  hradial50 : h.Has zradial50
  hlongitudinal51 : h.Has zlongitudinal51
  hflux53 : h.Has zflux53
  hradial54 : h.Has zradial54
  hlongitudinal53 : h.Has zlongitudinal53
  hflux54 : h.Has zflux54
  hradial55 : h.Has zradial55
  hlongitudinal54 : h.Has zlongitudinal54
  hmass53 : h.Has zmass53
  hflux50 : h.Has zflux50
  hlongitudinal50 : h.Has zlongitudinal50
  hmass52 : h.Has zmass52
  hrot52 : h.Has zrot52
  hflux55 : h.Has zflux55
  hlongitudinal55 : h.Has zlongitudinal55
  hmass55 : h.Has zmass55
  hmass54 : h.Has zmass54
  hrot54 : h.Has zrot54

end QSR.Integration.LiveSx.StepGp.UpperGr
