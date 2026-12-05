import LeanVerify.Invariants
namespace LeanVerify
theorem agora_run_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : agora_runMint st amt val = none := by
  simp [agora_runMint, hLock]

theorem agora_run_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * agora_runUnitCostWei) : agora_runMint st amt val = none := by
  unfold agora_runMint
  simp [Nat.not_le_of_lt hUnder]

theorem agora_run_zero_owner_rejected (st : ContractState) :
    agora_runAcceptOwner st 0 = none := by
  simp [agora_runAcceptOwner]
end LeanVerify
