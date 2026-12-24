import Papers.WP.Proof.Spectral.Huang.RawUpper.RawTailDomainDefinitions
import Mathlib

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CoefficientIdentification
open Filter

theorem raw_tail_domain_eventually (n m R : ℕ) :
    ∀ᶠ g : ℕ in atTop,
      WP.V5.Spectral.RawTailDomain g n m R
        ⌊(WP.V5.Spectral.ambientFactorialIndex g n : ℝ) /
          (64 * (n + 1 : ℝ))⌋₊ := by
  let G := n+128*(R+m+1)*(n+1)+max m (R+1)+3
  refine eventually_atTop.2 ⟨G,?_⟩
  intro g hg
  have hgA : 128*(R+m+1)*(n+1) ≤ g := by dsimp [G] at hg;omega
  have hg3 : 3 ≤ g := by dsimp [G] at hg;omega
  have hgn : n ≤ g := by dsimp [G] at hg;omega
  have hgd : max m (R+1)+3 ≤ g := by dsimp [G] at hg;omega
  let N := ambientFactorialIndex g n
  let den : ℝ := 64*(n+1:ℝ)
  let J := ⌊(N:ℝ)/den⌋₊
  have hgN : g ≤ N := by dsimp [N,ambientFactorialIndex];omega
  have hN3 : N ≤ 3*g := by dsimp [N,ambientFactorialIndex];omega
  have hgD : g+max m (R+1) ≤ N+1 := by dsimp [N,ambientFactorialIndex];omega
  have hden : 0 < den := by dsimp [den];positivity
  have hd2 : (2:ℝ) ≤ den := by dsimp [den];nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hfloor : (J:ℝ) ≤ (N:ℝ)/den := Nat.floor_le (by positivity)
  have hNlarge : 64*(R+m+1)*(n+1) ≤ N :=
    (Nat.mul_le_mul_right (n+1)
      (Nat.mul_le_mul_right (R+m+1) (by decide : 64 ≤ 128))).trans (hgA.trans hgN)
  have htcast : (R+m+1:ℝ) ≤ (N:ℝ)/den := by
    apply (le_div_iff₀ hden).2
    have hh : ((64*(R+m+1)*(n+1):ℕ):ℝ) ≤ N := by exact_mod_cast hNlarge
    dsimp [den]
    push_cast at hh
    nlinarith
  have htJ : R+m+1 ≤ J := (Nat.le_floor_iff (by positivity : (0:ℝ) ≤ (N:ℝ)/den)).2 (by exact_mod_cast htcast)
  have hJ1 : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have hfstrict : (N:ℝ) < ((J:ℝ)+1)*den :=
    (div_lt_iff₀ hden).1 (Nat.lt_floor_add_one ((N:ℝ)/den))
  have hprod : den ≤ (J:ℝ)*den := le_mul_of_one_le_left hden.le hJ1
  have hlow : (N:ℝ)/(128*(n+1:ℝ)) ≤ J := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 128*(n+1:ℝ))).2
    dsimp [den] at hfstrict hprod
    nlinarith
  have hmul : (J:ℝ)*den ≤ N := (le_div_iff₀ hden).1 hfloor
  have h2J : 2*J ≤ N := by
    have h : (2:ℝ)*(J:ℝ) ≤ N :=
      (mul_le_mul_of_nonneg_right hd2 (Nat.cast_nonneg J)).trans (by nlinarith [hmul])
    exact_mod_cast h
  exact ⟨hgA,hgN,hN3,hgD,htJ,hlow,h2J,rfl⟩

end WP.V5.Spectral.CoefficientIdentification
