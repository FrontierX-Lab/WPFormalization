import Papers.WP.Proof.Topology.RationalSingularEventuallySmall
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologySequenceLemmas

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open WP.Topology.RationalSingularChains
open scoped Simplicial

namespace WP.Topology.RationalSubdivision

/-- A fixed-k genuine linear homotopy, never a simplex-dependent chain map. -/
def iteratedPrism (X : TopCat.{0}) :
    ℕ → (n : ℕ) → ((absolute X).X n ⟶ (absolute X).X (n + 1)) :=
  Nat.rec (fun _ => 0) (fun k previous n => previous n +
    (singularSubdivisionPower X k).f n ≫ singularPrism X n)

@[simp] lemma iteratedPrism_zero (X : TopCat.{0}) (n : ℕ) :
    iteratedPrism X 0 n = 0 := rfl

lemma iteratedPrism_succ (X : TopCat.{0}) (k n : ℕ) :
    iteratedPrism X (k + 1) n = iteratedPrism X k n +
      (singularSubdivisionPower X k).f n ≫ singularPrism X n := rfl

lemma iteratedPrism_eq_sum (X : TopCat.{0}) (k n : ℕ) :
    iteratedPrism X k n = ∑ i ∈ Finset.range k,
      (singularSubdivisionPower X i).f n ≫ singularPrism X n := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedPrism_succ, Finset.sum_range_succ, ih]

lemma iteratedPrism_boundary_zero (X : TopCat.{0}) (k : ℕ) :
    iteratedPrism X k 0 ≫ (absolute X).d 1 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedPrism_succ, Preadditive.add_comp, Category.assoc,
      singularPrism_boundary_zero, comp_zero, ih, add_zero]

lemma iteratedPrism_boundary_succ (X : TopCat.{0}) (k n : ℕ) :
    iteratedPrism X k (n + 1) ≫ (absolute X).d (n + 2) (n + 1) =
      𝟙 _ - (singularSubdivisionPower X k).f (n + 1) -
        (absolute X).d (n + 1) n ≫ iteratedPrism X k n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc := (singularSubdivisionPower X k).comm (n + 1) n
    simp only [iteratedPrism_succ, Preadditive.add_comp, Category.assoc,
      singularPrism_boundary_succ, Preadditive.comp_sub, Category.comp_id,
      Preadditive.comp_add]
    rw [← Category.assoc ((singularSubdivisionPower X k).f (n + 1))
      ((absolute X).d (n + 1) n), hc, Category.assoc, ih]
    change _ = 𝟙 _ -
      ((singularSubdivisionPower X k).f (n + 1) ≫ singularSubdivision X (n + 1)) - _
    abel

lemma singularSubdivisionPower_preserves_small {ι : Type} (X : TopCat.{0})
    (U : ι → Set X) (k n : ℕ) (c : (absolute X).X n)
    (hc : c ∈ Set.range ((smallInclusion X U).f n)) :
    (singularSubdivisionPower X k).f n c ∈ Set.range ((smallInclusion X U).f n) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [singularSubdivisionPower_succ_apply]
    exact singularSubdivision_preserves_small X U n _ ih

lemma iteratedPrism_preserves_small {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (k n : ℕ) (c : (absolute X).X n)
    (hc : c ∈ Set.range ((smallInclusion X U).f n)) :
    iteratedPrism X k n c ∈ Set.range ((smallInclusion X U).f (n + 1)) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    change _ ∈ LinearMap.range ((smallInclusion X U).f (n + 1)).hom
    have hp := singularPrism_preserves_small X U n _
      (singularSubdivisionPower_preserves_small X U k n c hc)
    exact Submodule.add_mem _ ih hp


@[simp] lemma singularSubdivisionPower_degree_zero (X : TopCat.{0}) (k : ℕ) :
    (singularSubdivisionPower X k).f 0 = 𝟙 _ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (singularSubdivisionPower X k).f 0 ≫ singularSubdivision X 0 = 𝟙 _
    rw [singularSubdivision_zero, Category.comp_id, ih]

lemma degree_zero_small {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (hcover : ∀ x : X, ∃ i, x ∈ interior (U i)) (c : (absolute X).X 0) :
    c ∈ Set.range ((smallInclusion X U).f 0) := by
  obtain ⟨K, hK⟩ := chain_eventually_small X U hcover 0 c
  simpa only [singularSubdivisionPower_degree_zero, ModuleCat.id_apply] using hK K le_rfl

abbrev smallPair {ι : Type} (X : TopCat.{0}) (U : ι → Set X) : SSetPair.{0} :=
  SSetPair.of (smallSing X U).ι

abbrev smallQuotient {ι : Type} (X : TopCat.{0}) (U : ι → Set X) :=
  (smallPair X U).chainComplex coefficient

abbrev smallProjection {ι : Type} (X : TopCat.{0}) (U : ι → Set X) :
    absolute X ⟶ smallQuotient X U := (smallPair X U).chainComplexπ coefficient

abbrev smallSequence {ι : Type} (X : TopCat.{0}) (U : ι → Set X) :=
  (smallPair X U).chainComplexShortComplex coefficient

lemma smallSequence_shortExact {ι : Type} (X : TopCat.{0}) (U : ι → Set X) :
    (smallSequence X U).ShortExact :=
  (smallPair X U).shortExact_chainComplexShortComplex coefficient

lemma smallProjection_kills_small {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (n : ℕ) (c : (absolute X).X n)
    (hc : c ∈ Set.range ((smallInclusion X U).f n)) :
    (smallProjection X U).f n c = 0 := by
  obtain ⟨b, rfl⟩ := hc
  exact congrArg (fun f => f b) ((smallPair X U).chainComplex_condition_f coefficient n)

lemma smallProjection_kernel {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (n : ℕ) (c : (absolute X).X n) (hc : (smallProjection X U).f n c = 0) :
    c ∈ Set.range ((smallInclusion X U).f n) := by
  have he := (smallSequence_shortExact X U).exact.map
    (HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.down ℕ) n)
  exact (ShortComplex.moduleCat_exact_iff _).mp he c hc

lemma smallQuotient_cycle_boundary_succ {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (hcover : ∀ x : X, ∃ i, x ∈ interior (U i)) (n : ℕ)
    (z : (smallQuotient X U).X (n + 1))
    (hz : (smallQuotient X U).d (n + 1) n z = 0) :
    ∃ b : (smallQuotient X U).X (n + 2),
      (smallQuotient X U).d (n + 2) (n + 1) b = z := by
  have he : Function.Surjective ((smallProjection X U).f (n + 1)) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨c, hc⟩ := he z
  have hd : (smallProjection X U).f n ((absolute X).d (n + 1) n c) = 0 := by
    calc
      _ = (smallQuotient X U).d (n + 1) n
          ((smallProjection X U).f (n + 1) c) :=
        (congrArg (fun f => f c) ((smallProjection X U).comm (n + 1) n)).symm
      _ = 0 := by rw [hc, hz]
  have hdc := smallProjection_kernel X U n _ hd
  obtain ⟨k, hk⟩ := chain_eventually_small X U hcover (n + 1) c
  have hsk := smallProjection_kills_small X U (n + 1) _ (hk k le_rfl)
  have hdk := smallProjection_kills_small X U (n + 1) _
    (iteratedPrism_preserves_small X U k n _ hdc)
  have hId := congrArg (fun f => f c) (iteratedPrism_boundary_succ X k n)
  change (absolute X).d (n + 2) (n + 1) (iteratedPrism X k (n + 1) c) =
    c - (singularSubdivisionPower X k).f (n + 1) c -
      iteratedPrism X k n ((absolute X).d (n + 1) n c) at hId
  refine ⟨(smallProjection X U).f (n + 2) (iteratedPrism X k (n + 1) c), ?_⟩
  calc
    _ = (smallProjection X U).f (n + 1)
        ((absolute X).d (n + 2) (n + 1) (iteratedPrism X k (n + 1) c)) :=
      congrArg (fun f => f (iteratedPrism X k (n + 1) c))
        ((smallProjection X U).comm (n + 2) (n + 1))
    _ = z := by rw [hId, map_sub, map_sub, hsk, hdk, sub_zero, sub_zero, hc]

lemma smallQuotient_degree_zero_eq_zero {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (hcover : ∀ x : X, ∃ i, x ∈ interior (U i))
    (z : (smallQuotient X U).X 0) : z = 0 := by
  have he : Function.Surjective ((smallProjection X U).f 0) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨c, rfl⟩ := he z
  exact smallProjection_kills_small X U 0 c (degree_zero_small X U hcover c)

lemma smallQuotient_exactAt {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (hcover : ∀ x : X, ∃ i, x ∈ interior (U i)) (n : ℕ) :
    (smallQuotient X U).ExactAt n := by
  cases n with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' (K := smallQuotient X U)
        (j := 0) (i := 1) (k := 0) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro z _
    refine ⟨0, ?_⟩
    simpa only [map_zero] using (smallQuotient_degree_zero_eq_zero X U hcover z).symm
  | succ n =>
    rw [HomologicalComplex.exactAt_iff' (K := smallQuotient X U)
        (j := n + 1) (i := n + 2) (k := n) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    exact smallQuotient_cycle_boundary_succ X U hcover n

lemma smallQuotient_homology_isZero {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (hcover : ∀ x : X, ∃ i, x ∈ interior (U i)) (n : ℕ) :
    IsZero ((smallQuotient X U).homology n) :=
  (smallQuotient_exactAt X U hcover n).isZero_homology

/-- Actual small inclusion, proved via genuine quotient cycles, in every degree. -/
theorem smallInclusion_quasiIso {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (hcover : ∀ x : X, ∃ i, x ∈ interior (U i)) : QuasiIso (smallInclusion X U) := by
  rw [_root_.quasiIso_iff]
  intro n
  rw [_root_.quasiIsoAt_iff_isIso_homologyMap]
  have hs := smallSequence_shortExact X U
  have h0 := smallQuotient_homology_isZero X U hcover n
  have h1 := smallQuotient_homology_isZero X U hcover (n + 1)
  have hm : Mono (HomologicalComplex.homologyMap (smallInclusion X U) n) :=
    (hs.homology_exact₁ (n + 1) n rfl).mono_g (h1.eq_of_src _ _)
  have he : Epi (HomologicalComplex.homologyMap (smallInclusion X U) n) :=
    (hs.homology_exact₂ n).epi_f (h0.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end WP.Topology.RationalSubdivision
