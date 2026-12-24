import Papers.WP.Proof.External.V5Foundations.ClassicalBesselZeroEnumeration
import Papers.WP.Proof.Analysis.BesselZeros
import Papers.WP.Proof.Analysis.BesselSimple
import Papers.WP.Proof.Analysis.CriticalBesselData
/-! Genuine square-coordinate transfer from standard J0 zeros to actual
X' zeros, including the original first-root infimum normalization. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsAProductProof
open Set WP.Analysis

lemma actual_a_catalog_from_j0 (ξ : ℕ → ℝ) (hξ : StrictMono ξ)
    (hpos : ∀ j,0<ξ j)
    (hall : ∀ x : ℝ,0<x → (besselJ₀ (x:ℂ)=0 ↔ ∃ j,x=ξ j)) :
    ∃ η : ℕ → ℝ, StrictMono η ∧ (∀ j,0<η j) ∧ η 0=y₀ ∧
      (∀ z : ℂ,deriv X z=0 ↔ ∃ j,z=(η j:ℂ)) ∧
      (∀ j,iteratedDeriv 2 X (η j)≠0) := by
  let η : ℕ → ℝ := fun j => (ξ j)^2/4
  have hηpos (j : ℕ) : 0<η j := by
    dsimp [η]
    exact div_pos (sq_pos_of_pos (hpos j)) (by norm_num)
  have hηmono : StrictMono η := by
    intro i j hij
    have hi := hpos i
    have hj := hpos j
    have hs := hξ hij
    dsimp [η]
    nlinarith [mul_pos (sub_pos.mpr hs) (add_pos hj hi)]
  have hηroot (j : ℕ) : deriv X (η j)=0 := by
    have he : (η j:ℂ)=(ξ j:ℂ)^2/4 := by dsimp [η];push_cast;rfl
    rw [he,←besselJ0_eq_X_deriv_square]
    exact (hall (ξ j) (hpos j)).mpr ⟨j,rfl⟩
  have hηall (z : ℂ) : deriv X z=0 ↔ ∃ j,z=(η j:ℂ) := by
    constructor
    · intro hz
      obtain ⟨hi,hp⟩ := derivX_zero_real_pos z hz
      have hre : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hi]
      let w : ℝ := 2*Real.sqrt z.re
      have hwpos : 0<w := by dsimp [w];positivity
      have hw : w^2/4=z.re := by dsimp [w];nlinarith [Real.sq_sqrt hp.le]
      have hzero : besselJ₀ (w:ℂ)=0 := by
        rw [besselJ0_eq_X_deriv_square]
        have he : (w:ℂ)^2/4=(z.re:ℂ) := by exact_mod_cast hw
        rw [he,←hre]
        exact hz
      obtain ⟨j,hj⟩ := (hall w hwpos).mp hzero
      refine ⟨j,?_⟩
      have he : z.re=η j := by dsimp [η];rw [←hj];exact hw.symm
      rw [hre,he]
    · rintro ⟨j,rfl⟩
      exact hηroot j
  have hfirst : η 0=y₀ := by
    apply le_antisymm
    · obtain ⟨j,hj⟩ := (hηall (y₀:ℂ)).mp derivX_y₀_zero
      have he : y₀=η j := Complex.ofReal_injective hj
      rw [he]
      exact hηmono.monotone (Nat.zero_le j)
    · change sInf {y : ℝ | 0 < y ∧ deriv X y = 0} ≤ η 0
      exact csInf_le ⟨0,fun y hy => hy.1.le⟩ ⟨hηpos 0,hηroot 0⟩
  refine ⟨η,hηmono,hηpos,hfirst,hηall,?_⟩
  intro j
  exact derivX_zero_simple (η j) (by exact_mod_cast (hηpos j).ne') (hηroot j)

end WP.V5.FoundationsAProductProof
