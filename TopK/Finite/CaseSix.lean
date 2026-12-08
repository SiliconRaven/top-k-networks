import TopK.Finite.Dual
namespace TopK.Finite
set_option maxRecDepth 5000
set_option maxHeartbeats 300000000

theorem forb13 : ¬ Solvable 7 [1023,15423,24007,28377,30570,31668] := dual_ok (bits := 15) (m := 32767) (by decide +kernel)
#print axioms forb13

theorem forb14 : ¬ Solvable 6 [1023,1087,1479,1753,1898,948] := dual_ok (bits := 11) (m := 2047) (by decide +kernel)
#print axioms forb14

end TopK.Finite
