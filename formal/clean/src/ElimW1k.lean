import DataW1k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
theorem ruleW1k {F : Type} [Field F] [CharZero F] {x y A B C : F}
    (nz : A≠0 ∨ C≠0)
    (r0 : obs0W1k x y A B C=0) (r1 : obs1W1k x y A B C=0)
    (r2 : obs2W1k x y A B C=0) (r3 : obs3W1k x y A B C=0) :
    x=0 ∧ y=0 ∧ A=0 := by
  unfold obs0W1k at r0
  unfold obs1W1k at r1
  unfold obs2W1k at r2
  unfold obs3W1k at r3
  have eq2 : 151200*x^7*y - 1095600*x^6*y^2 + 4019780*x^5*y^3 - 9167250*x^4*y^4 + 13647230*x^3*y^5 - 13180159*x^2*y^6 + 7472185*x*y^7 - 1915474*y^8=0 := by
    rcases nz with h|h
    · refine (mul_eq_zero.mp ?_).resolve_right (mul_ne_zero (show (416:F)≠0 by norm_num) h)
      linear_combination
          (10483200*x^7*y - 66842880*x^6*y^2 + 225588480*x^5*y^3 - 467020320*x^4*y^4 + 626395744*x^3*y^5 - 528249696*x^2*y^6 + 247243776*x*y^7 - 45445504*y^8)*r0 +
          (-2795520*x^6*y + 15762240*x^5*y^2 - 48644960*x^4*y^3 + 89566360*x^3*y^4 - 104416728*x^2*y^5 + 70667012*x*y^6 - 21670168*y^7)*r1 +
          (87360*x^5*y - 411840*x^4*y^2 + 1097720*x^3*y^3 - 1629160*x^2*y^4 + 1420172*x*y^5 - 542568*y^6)*r2
    · refine (mul_eq_zero.mp ?_).resolve_right (mul_ne_zero (show (416:F)≠0 by norm_num) h)
      linear_combination
          (-6240*x^3*y + 11440*x^2*y^2 - 3120*x*y^3 - 15392*y^4)*r0 +
          (7280*x^2*y - 14976*x*y^2 + 9984*y^3)*r1 +
          (-520*x*y + 728*y^2)*r2
  have eq3 : 3477600*x^8*y - 28185600*x^7*y^2 + 116038980*x^6*y^3 - 302094340*x^5*y^4 + 532205220*x^4*y^5 - 643216232*x^3*y^6 + 514856608*x^2*y^7 - 248171631*x*y^8 + 54789902*y^9=0 := by
    rcases nz with h|h
    · refine (mul_eq_zero.mp ?_).resolve_right (mul_ne_zero (show (832:F)≠0 by norm_num) h)
      linear_combination
          (461260800*x^8*y - 3363010560*x^7*y^2 + 12885899520*x^6*y^3 - 31106712000*x^5*y^4 + 50721619104*x^4*y^5 - 56081782432*x^3*y^6 + 40377538656*x^2*y^7 - 16985429760*x*y^8 + 3114087808*y^9)*r0 +
          (-95746560*x^7*y + 629191680*x^6*y^2 - 2224539200*x^5*y^3 + 4878101280*x^4*y^4 - 7108001056*x^3*y^5 + 6732521120*x^2*y^6 - 3824190552*x*y^7 + 996634288*y^8)*r1 +
          (87360*x^5*y - 411840*x^4*y^2 + 1097720*x^3*y^3 - 1629160*x^2*y^4 + 1420172*x*y^5 - 542568*y^6)*r3
    · refine (mul_eq_zero.mp ?_).resolve_right (mul_ne_zero (show (832:F)≠0 by norm_num) h)
      linear_combination
          (-162240*x^4*y + 436800*x^3*y^2 - 470080*x^2*y^3 - 68640*x*y^4 + 190528*y^5)*r0 +
          (139360*x^3*y - 396448*x^2*y^2 + 497744*x*y^3 - 245024*y^4)*r1 +
          (-520*x*y + 728*y^2)*r3
  have z : (8547754307492769270402931383380711694721278475836606898152631644:F)*y^15=0 := by
    linear_combination (-5831063760647073045569970102526059135718543785840791944800*x^7 - 60470131140763986117496611112025543231370333501583704696000*x^6*y + 601567955472585698219075671333397906217297111545093618376060*x^5*y^2 - 2335383916412845246785541726644701300950394455072793509873220*x^4*y^3 + 5118345759849275956703446163026604610546234913776359214998500*x^3*y^4 - 6819185002586541770242657567426655641520367754677809309759904*x^2*y^5 + 5219241810314330773110454501339959271480800549275246637900512*x*y^6 - 1822152118385823143136250380803873850140058305745130971055657*y^7)*eq2 + (253524511332481436763911743588089527639936686340903997600*x^6 + 2846880273444723446138698871603165383522589521567307398800*x^5*y - 23851579861490130866535594329922365221408941177535396842460*x^4*y^2 + 79301199718990378594082955037703200473756860796267674978390*x^3*y^3 - 143062466333974192434198999034121454536850969064952686703750*x^2*y^4 + 143132249160745180375545185165881424495941910455156617128493*x*y^5 - 63547061144688184147607402738857586340060560149624147799237*y^6)*eq3
  have ey : y=0 := by
    by_contra ne
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ne) z
  subst y
  have nc : C≠0 := by
    intro e
    have na := nz.resolve_right (not_not.mpr e)
    exact na (by linear_combination r0/10 + 48*x^4*e)
  have eq : C*x^5=0 := by linear_combination (2*x*r0-r1)/8640
  have ex : x=0 := by
    by_contra ne
    exact mul_ne_zero nc (pow_ne_zero _ ne) eq
  subst x
  exact ⟨rfl,rfl,by linear_combination r0/10⟩

end QSR.Integration.Ord.AxisField.Lower
