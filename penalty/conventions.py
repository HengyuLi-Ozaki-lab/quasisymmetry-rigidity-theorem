"""Signs and units for the four finite data records."""
from paths import DATA
from rigorous import Q
BASE=DATA/"normalization.json"
RHO=[Q(".08"),Q(".16"),Q(".24")]
SCALE=Q("0.4086168654581454")
CHANNELS=[0,1,-1,2,-2,3,-3]
W=[Q(1,2)]+[Q(1,4)]*6
ARMS={"rigid":("blind801/rigid",1),"P":("blind801/shaped",1),
        "AU":("check801/shaped",1),"small_x10":("small801/shaped",10)}
FMT="normalized CF2 real v1, m=0,+1,-1,+2,-2,+3,-3"
