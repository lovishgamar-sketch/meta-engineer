import Lifecycle

/-- Phase 23: orb reachability witnesses from init (prefixes of win path). -/
theorem orb0_reachable :
    (runFull initFullState (List.replicate 2 (10, 0, 0, 0))).score >= 25 := by
  decide

theorem orb1_reachable :
    (runFull initFullState (List.replicate 4 (10, 0, 0, 0))).score >= 50 := by
  decide

theorem orb2_reachable :
    (runFull initFullState (List.replicate 5 (10, 0, 0, 0))).score >= 75 := by
  decide

theorem orb3_reachable :
    (runFull initFullState (List.replicate 6 (10, 0, 0, 0))).status = .won := by
  decide

theorem all_orbs_collectible_in_one_trace :
    (runFull initFullState winWitness).score >= 100 ∧
    (runFull initFullState winWitness).status = .won := by
  decide

#check orb0_reachable
#check all_orbs_collectible_in_one_trace
