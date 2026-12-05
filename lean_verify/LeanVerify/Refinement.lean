import LeanVerify.Correctness
namespace LeanVerify
def agora_runInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (agora_runMint agora_runInit 2 (2 * agora_runUnitCostWei)).isSome = true := by decide
example : agora_runMint { agora_runInit with locked := 2 } 1 agora_runUnitCostWei = none := by decide
example : agora_runAcceptOwner agora_runInit 0 = none := by decide
end LeanVerify
