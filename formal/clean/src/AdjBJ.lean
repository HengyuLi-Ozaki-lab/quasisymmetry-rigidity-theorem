import HandsBJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB
noncomputable def adj00 : Form65 :=
    (.mul (powHW1j (.atom 2) 19) (.mul (powHW1j (.atom 9) 3) (.mul (powHW1j (.atom 14) 18) (.add (.mul (.atom 2) (.add (.mul (.lit (13797095098562685960192)) (.atom 1))
    (.mul (.atom 0) (.add (.mul (.lit (-9045359652962492743680)) (.atom 5))
    (.mul (.lit (27136078958887478231040)) (.atom 4))))))
    (.mul (.atom 14) (.add (.mul (.lit (3392009869860934778880)) (.atom 2))
    (.mul (.atom 14) (.add (.mul (.atom 1) (.add (.mul (.lit (-234022386370250539008)) (.atom 4))
    (.add (.mul (.lit (78007462123416846336)) (.atom 5))
    (.mul (.lit (140481603137364295680)) (.mul (.atom 0) (.atom 1))))))
    (.mul (.atom 14) (.add (.add (.mul (.lit (-9576446661010391040)) (.atom 5))
    (.mul (.lit (28729339983031173120)) (.atom 4)))
    (.mul (.atom 0) (.add (.mul (.lit (-3591167497878896640)) (.atom 14))
    (.mul (.lit (6608379411978780672)) (.atom 1))))))))))))))

noncomputable def adj01 : Form65 :=
    (.mul (powHW1j (.atom 2) 17) (.mul (powHW1j (.atom 9) 3) (.mul (powHW1j (.atom 14) 18) (.add (.mul (.atom 1) (.add (.mul (.lit (-280038024139681824768)) (.atom 4))
    (.add (.mul (.lit (93346008046560608256)) (.atom 5))
    (.mul (.lit (129647233398000844800)) (.mul (.atom 0) (.atom 1))))))
    (.mul (.atom 14) (.add (.add (.mul (.lit (-2191220846163394560)) (.atom 4))
    (.mul (.lit (730406948721131520)) (.atom 5)))
    (.mul (.atom 0) (.add (.mul (.lit (273902605770424320)) (.atom 14))
    (.mul (.lit (-7099149759931219968)) (.atom 1))))))))))

noncomputable def adj02 : Form65 :=
    (.mul (powHW1j (.atom 2) 15) (.mul (powHW1j (.atom 9) 2) (.mul (powHW1j (.atom 14) 16) (.add (.add (.mul (.lit (-38042028579225600)) (.atom 4))
    (.mul (.lit (12680676193075200)) (.atom 5)))
    (.mul (.atom 0) (.add (.mul (.lit (4755253572403200)) (.atom 14))
    (.mul (.lit (19471882776477696)) (.atom 1))))))))

noncomputable def adj03 : Form65 :=
    (.mul (powHW1j (.atom 2) 14) (.mul (powHW1j (.atom 9) 2) (.mul (powHW1j (.atom 14) 15) (.add (.add (.mul (.lit (95105071448064)) (.atom 14))
    (.mul (.lit (352241005363200)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (-253613523861504)) (.atom 5))
    (.mul (.lit (760840571584512)) (.atom 4))))))))

noncomputable def lhs0 : Form65 :=
    (.add (.add (.mul adj00 handG)
    (.mul adj01 handB))
    (.add (.mul adj02 handC)
    (.mul adj03 handF)))

theorem cert0 : exactBF (subHW1j lhs0 (.mul detBJ (.atom 10)))=true := by decide +kernel
noncomputable def adj10 : Form65 :=
    (.mul (powHW1j (.atom 2) 19) (.mul (powHW1j (.atom 9) 3) (.mul (powHW1j (.atom 14) 18) (.add (.mul (.atom 2) (.add (.mul (.lit (-32574981261844511981568)) (.atom 1))
    (.mul (.atom 0) (.add (.mul (.lit (-54272157917774956462080)) (.atom 4))
    (.mul (.lit (18090719305924985487360)) (.atom 5))))))
    (.mul (.atom 14) (.add (.mul (.lit (-6784019739721869557760)) (.atom 2))
    (.mul (.atom 14) (.add (.mul (.atom 1) (.add (.mul (.lit (-366907757240915066880)) (.mul (.atom 0) (.atom 1)))
    (.add (.mul (.lit (-156014924246833692672)) (.atom 5))
    (.mul (.lit (468044772740501078016)) (.atom 4)))))
    (.mul (.atom 14) (.add (.add (.mul (.lit (-57458679966062346240)) (.atom 4))
    (.mul (.lit (19152893322020782080)) (.atom 5)))
    (.mul (.atom 0) (.add (.mul (.lit (7182334995757793280)) (.atom 14))
    (.mul (.lit (8130962292121534464)) (.atom 1))))))))))))))

noncomputable def adj11 : Form65 :=
    (.mul (powHW1j (.atom 2) 17) (.mul (powHW1j (.atom 9) 3) (.mul (powHW1j (.atom 14) 18) (.add (.mul (.atom 1) (.add (.mul (.lit (-285223913475601858560)) (.mul (.atom 0) (.atom 1)))
    (.add (.mul (.lit (-186692016093121216512)) (.atom 5))
    (.mul (.lit (560076048279363649536)) (.atom 4)))))
    (.mul (.atom 14) (.add (.add (.mul (.lit (-1460813897442263040)) (.atom 5))
    (.mul (.lit (4382441692326789120)) (.atom 4)))
    (.mul (.atom 0) (.add (.mul (.lit (-547805211540848640)) (.atom 14))
    (.mul (.lit (35152863315395346432)) (.atom 1))))))))))

noncomputable def adj12 : Form65 :=
    (.mul (powHW1j (.atom 2) 15) (.mul (powHW1j (.atom 9) 2) (.mul (powHW1j (.atom 14) 16) (.add (.add (.mul (.lit (-25361352386150400)) (.atom 5))
    (.mul (.lit (76084057158451200)) (.atom 4)))
    (.mul (.atom 0) (.add (.mul (.lit (-9510507144806400)) (.atom 14))
    (.mul (.lit (-46185840623222784)) (.atom 1))))))))

noncomputable def adj13 : Form65 :=
    (.mul (powHW1j (.atom 2) 14) (.mul (powHW1j (.atom 9) 2) (.mul (powHW1j (.atom 14) 15) (.add (.add (.mul (.lit (-190210142896128)) (.atom 14))
    (.mul (.lit (-774930211799040)) (.atom 1)))
    (.mul (.atom 0) (.add (.mul (.lit (-1521681143169024)) (.atom 4))
    (.mul (.lit (507227047723008)) (.atom 5))))))))

noncomputable def lhs1 : Form65 :=
    (.add (.add (.mul adj10 handG)
    (.mul adj11 handB))
    (.add (.mul adj12 handC)
    (.mul adj13 handF)))

theorem cert1 : exactBF (subHW1j lhs1 (.mul detBJ (.atom 11)))=true := by decide +kernel
noncomputable def adj20 : Form65 :=
    (.mul (powHW1j (.atom 2) 19) (.mul (powHW1j (.atom 9) 3) (.mul (powHW1j (.atom 14) 16) (.add (.mul (.lit (-72362877223699941949440)) (.mul (.atom 0) (powHW1j (.atom 2) 2)))
    (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (7522607246268677750784)) (.mul (.atom 1) (.atom 2)))
    (.mul (.atom 14) (.add (.mul (.lit (-76611573288083128320)) (.atom 2))
    (.mul (.atom 0) (.mul (.atom 1) (.mul (.atom 14) (.add (.mul (.lit (-13732552372931002368)) (.atom 14))
    (.mul (.lit (70240801568682147840)) (.atom 1))))))))))))))

noncomputable def adj21 : Form65 :=
    (.mul (powHW1j (.atom 2) 17) (.mul (powHW1j (.atom 9) 3) (.mul (powHW1j (.atom 14) 16) (.add (.mul (.lit (746768064372484866048)) (.mul (.atom 1) (.atom 2)))
    (.mul (.atom 14) (.add (.mul (.lit (5843255589769052160)) (.atom 2))
    (.mul (.atom 0) (.mul (.atom 1) (.mul (.atom 14) (.add (.mul (.lit (-10205408200186920960)) (.atom 14))
    (.mul (.lit (64823616699000422400)) (.atom 1))))))))))))

noncomputable def adj22 : Form65 :=
    (.mul (powHW1j (.atom 2) 15) (.mul (powHW1j (.atom 9) 2) (.mul (powHW1j (.atom 14) 14) (.add (.mul (.lit (101445409544601600)) (.atom 2))
    (.mul (.mul (.lit (9735941388238848)) (.atom 0)) (.mul (.atom 1) (powHW1j (.atom 14) 2)))))))

noncomputable def adj23 : Form65 :=
    (.mul (powHW1j (.atom 2) 14) (.mul (powHW1j (.atom 9) 2) (.mul (powHW1j (.atom 14) 13) (.add (.mul (.lit (-2028908190892032)) (.mul (.atom 0) (.atom 2)))
    (.mul (.lit (176120502681600)) (.mul (.atom 1) (powHW1j (.atom 14) 2)))))))

noncomputable def lhs2 : Form65 :=
    (.add (.add (.mul adj20 handG)
    (.mul adj21 handB))
    (.add (.mul adj22 handC)
    (.mul adj23 handF)))

theorem cert2 : exactBF (subHW1j lhs2 (.mul detBJ (.atom 12)))=true := by decide +kernel
noncomputable def adj30 : Form65 :=
    (.mul (powHW1j (.atom 2) 17) (.mul (powHW1j (.atom 9) 2) (.mul (powHW1j (.atom 14) 16) (.add (.mul (.lit (-565334978310155796480)) (.atom 2))
    (.mul (.atom 0) (.mul (powHW1j (.atom 14) 2) (.add (.mul (.lit (598527916313149440)) (.atom 14))
    (.mul (.lit (-4875466382713552896)) (.atom 1)))))))))

noncomputable def adj31 : Form65 :=
    (.mul (.atom 0) (.mul (powHW1j (.atom 2) 15) (.mul (powHW1j (.atom 9) 2) (.mul (powHW1j (.atom 14) 16) (.add (.mul (.lit (-45650434295070720)) (.atom 14))
    (.mul (.lit (-5834125502910038016)) (.atom 1)))))))

noncomputable def adj32 : Form65 :=
    (.mul (.mul (.lit (-792542262067200)) (.atom 0)) (.mul (powHW1j (.atom 2) 13) (.mul (.atom 9) (powHW1j (.atom 14) 14))))

noncomputable def adj33 : Form65 :=
    (.mul (.mul (.lit (-15850845241344)) (powHW1j (.atom 2) 12)) (.mul (.atom 9) (powHW1j (.atom 14) 13)))

noncomputable def lhs3 : Form65 :=
    (.add (.add (.mul adj30 handG)
    (.mul adj31 handB))
    (.add (.mul adj32 handC)
    (.mul adj33 handF)))

theorem cert3 : exactBF (subHW1j lhs3 (.mul detBJ (.atom 18)))=true := by decide +kernel

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
