import TopK.Finite.Bridge
import TopK.Finite.Cases

namespace TopK.Finite

theorem blocked0 : Blocked 6 3 [15,23,39,25,41,49] :=
  blocked (by decide +kernel) forb0

theorem blocked1 : Blocked 6 3 [15,23,39,25,43,51] :=
  blocked (by decide +kernel) forb1

theorem blocked2 : Blocked 6 4 [15,23,39,27,45,54] :=
  blocked (by decide +kernel) forb2

theorem blocked3 : Blocked 6 4 [15,23,39,25,41,49,27,29,43,45] :=
  blocked (by decide +kernel) forb3

theorem blocked4 : Blocked 6 4 [15,23,39,25,43,51,27,29] :=
  blocked (by decide +kernel) forb4

theorem blocked5 : Blocked 6 4 [15,23,39,25,43,51,45,53] :=
  blocked (by decide +kernel) forb5

theorem blocked6 : Blocked 7 5 [15,23,39,25,41,49,71,75,83,99] :=
  blocked (by decide +kernel) forb6

theorem blocked7 : Blocked 7 5 [15,23,39,25,43,51,71,75,83,99] :=
  blocked (by decide +kernel) forb7

theorem blocked8 : Blocked 7 5 [15,23,39,25,43,51,71,77,85] :=
  blocked (by decide +kernel) forb8

theorem blocked9 : Blocked 6 5 [15,51,29,27,23,46,43,39] :=
  blocked (by decide +kernel) forb9

theorem blocked10 : Blocked 6 4 [15,49,29,27,23,45,43,39] :=
  blocked (by decide +kernel) forb10

theorem blocked11 : Blocked 6 5 [15,49,29,27,23,45,43,39,51,53,57] :=
  blocked (by decide +kernel) forb11

theorem blocked12 : Blocked 7 6 [15,49,29,27,23,45,43,39,71,75,83,99] :=
  blocked (by decide +kernel) forb12

theorem blocked13 : Blocked 6 7 [15,23,39,27,43,51,29,45,53,57,30,46,54,58,60] :=
  blocked (by decide +kernel) forb13

theorem blocked14 : Blocked 6 6 [15,23,39,27,43,51,29,45,53,57,30] :=
  blocked (by decide +kernel) forb14

end TopK.Finite
