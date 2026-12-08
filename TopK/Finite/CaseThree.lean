import TopK.Finite.Checker
namespace TopK.Finite
set_option maxRecDepth 5000
set_option maxHeartbeats 300000000

theorem forb0 : ¬ Solvable 3 [63,7,7,25,42,52] := block_ok (by decide +kernel)
#print axioms forb0

theorem forb1 : ¬ Solvable 3 [63,55,7,25,42,52] := block_ok (by decide +kernel)
#print axioms forb1

theorem forb2 : ¬ Solvable 4 [31,47,55,25,42,52] := block_ok (by decide +kernel)
#print axioms forb2

theorem forb3 : ¬ Solvable 4 [1023,327,647,985,234,820] := block_ok (by decide +kernel)
#print axioms forb3

theorem forb4 : ¬ Solvable 4 [255,119,135,217,234,52] := block_ok (by decide +kernel)
#print axioms forb4

theorem forb5 : ¬ Solvable 4 [255,55,199,89,170,244] := block_ok (by decide +kernel)
#print axioms forb5

theorem forb6 : ¬ Solvable 5 [1023,967,71,153,298,564,960] := block_ok (by decide +kernel)
#print axioms forb6

theorem forb7 : ¬ Solvable 5 [1023,1015,71,153,298,564,960] := block_ok (by decide +kernel)
#print axioms forb7

theorem forb8 : ¬ Solvable 5 [511,119,455,153,298,52,448] := block_ok (by decide +kernel)
#print axioms forb8

end TopK.Finite
