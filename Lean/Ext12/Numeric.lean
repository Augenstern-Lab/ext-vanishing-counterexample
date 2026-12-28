module

/-! Integer data of the 63-block construction. -/
public section
namespace Ext12.Numeric

theorem dimension : (1 + 583884 + 262080 + 1750329 + 3 : Nat) = 2596297 := by decide

theorem parameters :
    3 * 1323 + 579915 = 583884 ∧
    3 * 583884 - 1323 = 1750329 ∧
    63 * (64 * 65) = 262080 ∧
    63 * (64 + 64 * 65 * 66 / 6) = 2886912 ∧
    2886912 - 262080 = 1323 * (3*1323 - 1) / 2 := by decide

def sym (n : Nat) := n * (n+1) / 2
def alt (n : Nat) := n * (n-1) / 2

theorem signs :
    sym 1323 - 3 * 262080 = 89586 ∧
    alt 1323 - 262080 = 612423 ∧
    sym 3 * 1750329 - 3 * 583884 - 3 * 2886912 = 89586 ∧
    alt 3 * 1750329 - 3 * 583884 - 2886912 = 612423 ∧
    1323^2 + 4*2886912 + 21 = 13297998 := by decide

theorem margins :
    54 * (45824 - 2*1323) > 4 * 579915 ∧
    2886912 ≤ 5 * 579915 ∧
    63 * (45824 - 62 * 61 * 60 / 6) < 579915 ∧
    7 * 2 * 64 < 1323 := by decide

end Ext12.Numeric
