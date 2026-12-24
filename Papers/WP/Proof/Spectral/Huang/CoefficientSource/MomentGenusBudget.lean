import Mathlib

namespace WP.V5.Spectral.CoefficientComposite

/-- The original additive threshold is dominated by the literal source
fixed-multiplier moment threshold. No n^2/g smallness is assumed. -/
theorem moment_genus_budget (C c K rho q s : ℕ) (hC : 2 ≤ C)
    (hcC : C+2 ≤ c) (hcK : C*K ≤ c) (hq : 1 ≤ q) (hs : 1 ≤ s) (hrho : rho ≤ K*q) :
    C*s^2+(C*rho)^C*s ≤ (c*q*s)^c := by
  let u := c*q*s
  have hcc : C ≤ c := by omega
  have hcq : c ≤ c*q := le_mul_of_one_le_right (Nat.zero_le _) hq
  have hqu : c*q ≤ u := le_mul_of_one_le_right (Nat.zero_le _) hs
  have h2 : 2 ≤ u := (by omega : 2 ≤ c).trans (hcq.trans hqu)
  have h1 : 1 ≤ u := by omega
  have hcu : C ≤ u := hcc.trans (hcq.trans hqu)
  have hsu : s ≤ u := le_mul_of_one_le_left (Nat.zero_le _) (by omega : 1 ≤ c*q)
  have hru : C*rho ≤ u := by
    calc
      _  ≤  C*(K*q) := Nat.mul_le_mul_left C hrho
      _ = (C*K)*q := by ring
      _  ≤  c*q := Nat.mul_le_mul_right q hcK
      _  ≤  u := hqu
  have ha : C*s^2 ≤ u^3 := by
    calc
      _  ≤  u*u^2 := by gcongr
      _ = _ := by ring
  have hb : (C*rho)^C*s ≤ u^(C+1) := by
    calc
      _  ≤  u^C*u := by gcongr
      _ = _ := (pow_succ _ _).symm
  have h3 : u^3 ≤ u^(C+1) := pow_le_pow_right₀ h1 (by omega)
  calc
    _  ≤  u^3+u^(C+1) := add_le_add ha hb
    _  ≤  u^(C+1)+u^(C+1) := add_le_add h3 le_rfl
    _ = 2*u^(C+1) := by ring
    _  ≤  u*u^(C+1) := Nat.mul_le_mul_right _ h2
    _ = u^(C+2) := by rw [pow_succ];ring
    _  ≤  _ := pow_le_pow_right₀ h1 hcC
end WP.V5.Spectral.CoefficientComposite
