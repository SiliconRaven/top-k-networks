import TopK.Finite.Checker
namespace TopK.Finite
set_option maxRecDepth 5000
set_option maxHeartbeats 300000000

theorem forb9 : ¬ Solvable 5 [223,251,181,109,30,226] := block_ok (by decide +kernel)
#print axioms forb9

theorem forb10 : ¬ Solvable 4 [255,217,181,109,30,226] := block_ok (by decide +kernel)
#print axioms forb10

theorem forb11 : ¬ Solvable 5 [2047,473,693,1133,1822,2018] := block_ok (by decide +kernel)
#print axioms forb11

end TopK.Finite
