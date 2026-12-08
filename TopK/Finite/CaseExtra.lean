import TopK.Finite.Checker
namespace TopK.Finite
set_option maxRecDepth 5000
set_option maxHeartbeats 300000000

theorem forb12 : ¬ Solvable 6 [4095,4057,437,621,1054,2274,3840] := block_ok (by decide +kernel)
#print axioms forb12

end TopK.Finite
