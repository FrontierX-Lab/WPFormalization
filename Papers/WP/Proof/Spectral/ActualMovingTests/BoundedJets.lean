import Papers.WP.Proof.Spectral.ActualMovingTests.BoundedTest
import Mathlib
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ScaledComposition
open Set Filter
open scoped Topology

/-- A finite collection of pointwise scalar bounds has one bound, selected
before any later scale parameter. -/
lemma finite_uniform_bound (f : ℕ → ℝ → ℝ) (s : Set ℝ)
    (h : ∀ i : ℕ, ∃ B : ℝ, 0<B ∧ ∀ x ∈ s, f i x≤B) (R : ℕ) :
    ∃ B : ℝ, 0<B ∧ ∀ i≤R, ∀ x ∈ s, f i x≤B := by
  induction R with
  | zero =>
    obtain ⟨B,hB,hbound⟩ := h 0
    refine ⟨B,hB,?_⟩
    intro i hi x hx
    have hi0 : i=0 := by omega
    subst i
    exact hbound x hx
  | succ R ih =>
    obtain ⟨B,hB,hbound⟩ := ih
    obtain ⟨C,hC,hCbound⟩ := h (R+1)
    refine ⟨max B C,hB.trans_le (le_max_left _ _),?_⟩
    intro i hi x hx
    by_cases hiR : i≤R
    · exact (hbound i hiR x hx).trans (le_max_left _ _)
    · have hi' : i=R+1 := by omega
      subst i
      exact (hCbound x hx).trans (le_max_right _ _)

/-- Actual compactness produces every fixed finite jet bound from ordinary
smoothness on a set; no derivative bound is a field or premise. -/
lemma compact_jets_bounded (J : ℝ → ℝ) (s K : Set ℝ)
    (hJ : ContDiffOn ℝ (⊤:ℕ∞) J s) (hs : UniqueDiffOn ℝ s)
    (hK : IsCompact K) (hKs : K⊆s) (R : ℕ) :
    ∃ B : ℝ, 0<B ∧ ∀ i≤R, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ i J s x‖≤B := by
  apply finite_uniform_bound (fun i x => ‖iteratedFDerivWithin ℝ i J s x‖) K _ R
  intro i
  have hc := (hJ.continuousOn_iteratedFDerivWithin (by simp : (i:WithTop ℕ∞)≤(↑(⊤:ℕ∞):WithTop ℕ∞)) hs).norm.mono hKs
  obtain ⟨U,hU⟩ := (hK.image_of_continuousOn hc).bddAbove
  refine ⟨max U 0+1,by positivity,?_⟩
  intro x hx
  have hh := hU (mem_image_of_mem _ hx)
  exact hh.trans (by linarith [le_max_left U 0])

/-- Each positive-half-axis jet has a constant tail. Order zero retains the
original constant V; every positive order has zero tail. -/
lemma positive_test_jet_constant_tail (φ : ℝ → ℝ)
    (htail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T≤t → φ t=V) (i : ℕ) :
    ∃ T V : ℝ, ∀ t : ℝ, T≤t → iteratedDerivWithin i φ (Ici 0) t=V := by
  have htail' : ∃ T V : ℝ, ∀ t : ℝ, T≤t → φ t=V := by
    rcases htail with hs | hs
    · obtain ⟨T,hT⟩ := (show IsCompact (tsupport φ) from hs).bddAbove
      refine ⟨T+1,0,?_⟩
      intro t ht
      by_contra hh
      have hm : t ∈ tsupport φ := subset_tsupport φ (show t∈Function.support φ from hh)
      have hle := hT hm
      linarith
    · exact hs
  obtain ⟨T,V,hV⟩ := htail'
  refine ⟨T+1,if i=0 then V else 0,?_⟩
  intro t ht
  have he : φ =ᶠ[𝓝 t] (fun _ => V) := by
    filter_upwards [Ioi_mem_nhds (show T<t by linarith)] with y hy
    exact hV y (show T≤y from le_of_lt hy)
  have hh := (he.filter_mono (nhdsWithin_le_nhds (s := Ici 0))).iteratedDerivWithin_eq (n := i) he.self_of_nhds
  rw [hh,iteratedDerivWithin_const]

/-- The source's TWO normal tail alternatives and only half-axis smoothness
produce one bound for all positive-half-axis jets through R. -/
lemma positive_test_jets_bounded (φ : ℝ → ℝ)
    (hφ : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0))
    (htail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T≤t → φ t=V) (R : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ i≤R, ∀ t : ℝ, 0≤t →
      ‖iteratedFDerivWithin ℝ i φ (Ici 0) t‖≤C := by
  apply finite_uniform_bound (fun i t => ‖iteratedFDerivWithin ℝ i φ (Ici 0) t‖) (Ici 0) _ R
  intro i
  have hc : ContinuousOn (iteratedDerivWithin i φ (Ici 0)) (Ici 0) :=
    hφ.continuousOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Ici 0)
  obtain ⟨C,hC,hbound⟩ := ActualMovingTests.positive_test_bounded
    (iteratedDerivWithin i φ (Ici 0)) hc (Or.inr (positive_test_jet_constant_tail φ htail i))
  refine ⟨C,hC,?_⟩
  intro t ht
  simpa only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,Real.norm_eq_abs] using hbound t ht

#print axioms finite_uniform_bound
#print axioms compact_jets_bounded
#print axioms positive_test_jet_constant_tail
#print axioms positive_test_jets_bounded
end WP.V5.Spectral.ScaledComposition
