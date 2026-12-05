import LeanVerify.Transitions
namespace LeanVerify
def agora_runSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= agora_runMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
