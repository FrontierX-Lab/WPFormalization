import Papers.WP.Proof.Spectral.ActualMovingTests.BoundedJets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ScaledComposition
open Set Filter
open scoped Topology

/-- Exact polynomial scale growth from ordinary compact J-jets and the
source's half-axis test assumptions. M is chosen BEFORE lambda. This is a
generic theorem; it does not establish the missing actual J endpoint bridge. -/
lemma scaled_composition_jets (J φ : ℝ → ℝ) (s K : Set ℝ)
    (hJ : ContDiffOn ℝ (⊤:ℕ∞) J s) (hs : UniqueDiffOn ℝ s)
    (hK : IsCompact K) (hKs : K⊆s) (hJpos : MapsTo J s (Ici 0))
    (hφ : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0))
    (htail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T≤t → φ t=V) (R : ℕ) :
    ∃ M : ℝ, 0<M ∧ ∀ lmb : ℝ, 1≤lmb → ∀ n≤R, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ n (fun y => φ (lmb*J y)) s x‖≤M*lmb^R := by
  obtain ⟨B,hB,hJB⟩ := compact_jets_bounded J s K hJ hs hK hKs R
  obtain ⟨C,hC,hφC⟩ := positive_test_jets_bounded φ hφ htail R
  let M : ℝ := (R.factorial:ℝ)*C*(B+1)^R
  refine ⟨M,by dsimp [M];positivity,?_⟩
  intro lmb hlmb n hn x hx
  have hlmb0 : 0≤lmb := zero_le_one.trans hlmb
  have hi : ContDiffOn ℝ (⊤:ℕ∞) (fun y => lmb*J y) s := contDiffOn_const.mul hJ
  have hmap : MapsTo (fun y => lmb*J y) s (Ici 0) :=
    fun y hy => mul_nonneg hlmb0 (hJpos hy)
  let D : ℝ := (B+1)*lmb
  have hD1 : 1≤D := by dsimp [D];nlinarith
  have hbound := norm_iteratedFDerivWithin_comp_le hφ hi (by simp : (n:WithTop ℕ∞)≤(↑(⊤:ℕ∞):WithTop ℕ∞))
    (uniqueDiffOn_Ici 0) hs hmap (hKs hx)
    (C := C) (D := D)
    (fun i hin => hφC i (hin.trans hn) _ (hmap (hKs hx)))
    (by
      intro i hi1 hin
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
        iteratedDerivWithin_const_mul_field,norm_mul,Real.norm_eq_abs,
        abs_of_nonneg hlmb0,← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      calc
        lmb*‖iteratedFDerivWithin ℝ i J s x‖ ≤ lmb*B :=
          mul_le_mul_of_nonneg_left (hJB i (hin.trans hn) x hx) hlmb0
        _ ≤ D := by dsimp [D];nlinarith
        _ ≤ D^i := le_self_pow₀ hD1 (by omega))
  change ‖iteratedFDerivWithin ℝ n (φ ∘ fun y => lmb*J y) s x‖ ≤ M*lmb^R
  apply hbound.trans
  calc
    (n.factorial:ℝ)*C*D^n ≤ (R.factorial:ℝ)*C*D^R := by
      gcongr
    _ = M*lmb^R := by dsimp [D,M];rw [mul_pow];ring

/-- The original c-range and exact exponent 2R. No epsilon loss and no
scale-dependent constant are introduced. -/
lemma scaled_composition_c_jets (J φ : ℝ → ℝ) (s K : Set ℝ)
    (hJ : ContDiffOn ℝ (⊤:ℕ∞) J s) (hs : UniqueDiffOn ℝ s)
    (hK : IsCompact K) (hKs : K⊆s) (hJpos : MapsTo J s (Ici 0))
    (hφ : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0))
    (htail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T≤t → φ t=V) (R : ℕ) :
    ∃ M : ℝ, 0<M ∧ ∀ c ∈ Ioc (0:ℝ) 1, ∀ n≤R, ∀ x ∈ K,
      |iteratedDerivWithin n (fun y => φ (J y/c^2)) s x|≤M/c^(2*R) := by
  obtain ⟨M,hM,hbound⟩ := scaled_composition_jets J φ s K hJ hs hK hKs hJpos hφ htail R
  refine ⟨M,hM,?_⟩
  intro c hc n hn x hx
  have hc2 : c^2≤1 := by nlinarith [hc.1,hc.2]
  have hlmb : 1≤(c^2)⁻¹ := by
    rw [← one_div]
    exact (one_le_div (sq_pos_of_pos hc.1)).mpr (by simpa using hc2)
  have hb := hbound ((c^2)⁻¹) hlmb n hn x hx
  simpa only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,Real.norm_eq_abs,
    div_eq_mul_inv,mul_comm ((c^2)⁻¹),inv_pow,← pow_mul] using hb

#print axioms scaled_composition_jets
#print axioms scaled_composition_c_jets
end WP.V5.Spectral.ScaledComposition
