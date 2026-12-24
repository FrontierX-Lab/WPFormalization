import Papers.WP.Proof.Spectral.Huang.RawUpper.SeparatingTailDefinitions
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-! Actual finite-genus raw upper bounds. All maxima are over literal finite
WP volume sums. No positivity of the denominator volume is assumed. -/
noncomputable section
namespace WP.V5.Spectral.RawUpper
open WP WP.External Finset

lemma raw_parameters_bounded (F g n h₀ a₀ k R J : ℕ) (hgF : g ≤ F)
    (hst : 3 ≤ 2*h₀+a₀+k)
    (hd : RawTailDomain g n (carrierComplexity h₀ a₀ k) R J) :
    g < 3*F+4 ∧ n < 3*F+4 ∧ h₀ < 3*F+4 ∧ a₀ < 3*F+4 ∧
      k < 3*F+4 ∧ R < 3*F+4 ∧ J < 3*F+4 := by
  have hn : n ≤ g := by
    have hp : n+1 ≤ 128*(R+carrierComplexity h₀ a₀ k+1)*(n+1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    exact (Nat.le_succ n).trans (hp.trans hd.1)
  have ht : R+carrierComplexity h₀ a₀ k+1 ≤ g := by
    have hp := Nat.le_mul_of_pos_right (R+carrierComplexity h₀ a₀ k+1)
      (by omega : 0 < 128*(n+1))
    nlinarith [hd.1]
  have hJ := hd.2.2.2.2.2.2.1
  have hN := hd.2.2.1
  simp only [carrierComplexity, ambientFactorialIndex] at ht hJ hN
  omega

structure BoundedPatternData (D : ℕ) where
  indices : Fin 7 → Fin D
  pattern : CarrierPattern (indices 4)
  deriving Fintype

namespace BoundedPatternData
def g {D} (d : BoundedPatternData D) := d.indices 0
def n {D} (d : BoundedPatternData D) := d.indices 1
def h₀ {D} (d : BoundedPatternData D) := d.indices 2
def a₀ {D} (d : BoundedPatternData D) := d.indices 3
def k {D} (d : BoundedPatternData D) := d.indices 4
def R {D} (d : BoundedPatternData D) := d.indices 5
def J {D} (d : BoundedPatternData D) := d.indices 6
end BoundedPatternData

lemma finite_family_upper {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i, f i ≤ M := by
  have hs : 0 ≤ ∑ i, |f i| := sum_nonneg (fun i _ => abs_nonneg (f i))
  refine ⟨1+∑ i, |f i|, by linarith, ?_⟩
  intro i
  have h := single_le_sum (fun j _ => abs_nonneg (f j)) (mem_univ i)
  exact (le_abs_self (f i)).trans (h.trans (by linarith))

/-- Every bounded-genus prefix of the two actual carrier-pattern raw upper
bounds has one common integer constant, including n=0 and zero volume. -/
theorem pattern_raw_upper_finite_prefix {P : PsiTheory}
    (G : WeilPeterssonGeometry P) (F : ℕ) :
    ∃ C : ℕ, 4 ≤ C ∧ ∀ g n h₀ a₀ k R J : ℕ, ∀ Θ : ℝ,
      3 ≤ g → g ≤ F → 3 ≤ 2*h₀+a₀+k →
      RawTailDomain g n (carrierComplexity h₀ a₀ k) R J → 1 ≤ Θ →
      ∀ p : CarrierPattern k,
        patternNearTail G p g n h₀ a₀ R J ≤
          Θ*((C*carrierOrder h₀ a₀ k R:ℕ):ℝ)^(8*carrierOrder h₀ a₀ k R)/
            (g:ℝ)^(R+1)*(n+1:ℝ)^(R+2) ∧
        patternDeepTail G p g n h₀ a₀ R J ≤
          Θ*((C*carrierOrder h₀ a₀ k R:ℕ):ℝ)^(3*carrierOrder h₀ a₀ k R)*
            (p.blocks.card+1:ℝ)^n*(ambientFactorialIndex g n+1:ℝ)^(2*p.blocks.card)/
              (Nat.choose (ambientFactorialIndex g n) J:ℝ) := by
  let near (d : BoundedPatternData (3*F+4)) : ℝ :=
    patternNearTail G d.pattern d.g d.n d.h₀ d.a₀ d.R d.J *
      (d.g:ℝ)^(d.R.val+1)/(d.n+1:ℝ)^(d.R.val+2)
  let deep (d : BoundedPatternData (3*F+4)) : ℝ :=
    patternDeepTail G d.pattern d.g d.n d.h₀ d.a₀ d.R d.J *
      (Nat.choose (ambientFactorialIndex d.g d.n) d.J:ℝ) /
        ((d.pattern.blocks.card+1:ℝ)^d.n.val*
          (ambientFactorialIndex d.g d.n+1:ℝ)^(2*d.pattern.blocks.card))
  obtain ⟨M,hM,hbound⟩ := finite_family_upper (fun d => max (near d) (deep d))
  obtain ⟨C,hC⟩ := exists_nat_gt (max 4 M)
  have hC4 : 4 ≤ C := by exact_mod_cast (le_max_left 4 M).trans hC.le
  have hMC : M ≤ (C:ℝ) := (le_max_right 4 M).trans hC.le
  refine ⟨C,hC4,?_⟩
  intro g n h₀ a₀ k R J Θ hg hgF hst hd hΘ p
  obtain ⟨hgg,hnn,hh,ha,hk,hR,hJ⟩ := raw_parameters_bounded F g n h₀ a₀ k R J hgF hst hd
  let d : BoundedPatternData (3*F+4) :=
    ⟨![⟨g,hgg⟩,⟨n,hnn⟩,⟨h₀,hh⟩,⟨a₀,ha⟩,⟨k,hk⟩,⟨R,hR⟩,⟨J,hJ⟩],p⟩
  have hn : near d ≤ M := (le_max_left _ _).trans (hbound d)
  have he : deep d ≤ M := (le_max_right _ _).trans (hbound d)
  have ht : 2 ≤ carrierOrder h₀ a₀ k R := by
    unfold carrierOrder carrierComplexity
    omega
  have hgp : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hchoose : 0 < (Nat.choose (ambientFactorialIndex g n) J:ℝ) := by
    exact_mod_cast Nat.choose_pos (show J ≤ ambientFactorialIndex g n by
      have := hd.2.2.2.2.2.2.1; omega)
  have hp (a : ℕ) (ha : 1 ≤ a) : M ≤ Θ*((C*carrierOrder h₀ a₀ k R:ℕ):ℝ)^a := by
    have hb : 1 ≤ ((C*carrierOrder h₀ a₀ k R:ℕ):ℝ) := by exact_mod_cast
      (show 1 ≤ C*carrierOrder h₀ a₀ k R by nlinarith)
    calc
      M ≤ (C:ℝ) := hMC
      _ ≤ ((C*carrierOrder h₀ a₀ k R:ℕ):ℝ) := by exact_mod_cast
        (show C ≤ C*carrierOrder h₀ a₀ k R by nlinarith)
      _ ≤ _ := le_self_pow₀ hb (by omega)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hΘ
  constructor
  · change patternNearTail G p g n h₀ a₀ R J*(g:ℝ)^(R+1)/(n+1:ℝ)^(R+2) ≤ M at hn
    have hn' := (div_le_iff₀ (by positivity : 0 < (n+1:ℝ)^(R+2))).mp hn
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hgp (R+1))).mpr
    have hmul := mul_le_mul_of_nonneg_right (hp (8*carrierOrder h₀ a₀ k R) (by omega))
      (by positivity : 0 ≤ (n+1:ℝ)^(R+2))
    have hh := hn'.trans hmul
    exact hh
  · change patternDeepTail G p g n h₀ a₀ R J*
      (Nat.choose (ambientFactorialIndex g n) J:ℝ)/
        ((p.blocks.card+1:ℝ)^n*(ambientFactorialIndex g n+1:ℝ)^(2*p.blocks.card)) ≤ M at he
    apply (le_div_iff₀ hchoose).mpr
    have he' := (div_le_iff₀ (by positivity : 0 <
      (p.blocks.card+1:ℝ)^n*(ambientFactorialIndex g n+1:ℝ)^(2*p.blocks.card))).mp he
    have hm := mul_le_mul_of_nonneg_right (hp (3*carrierOrder h₀ a₀ k R) (by omega))
      (by positivity : 0 ≤ (p.blocks.card+1:ℝ)^n*
        (ambientFactorialIndex g n+1:ℝ)^(2*p.blocks.card))
    exact he'.trans (by convert hm using 1; ring)

end WP.V5.Spectral.RawUpper
