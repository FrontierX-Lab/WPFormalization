import Papers.WP.Proof.Probability.SemiringCountRefinement
import Papers.WP.Proof.Probability.CountTopologyIndependence
import Papers.WP.Proof.Probability.TwoColorPointMeasuresHomeomorph
import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable
import Papers.WP.Proof.Probability.NNRealWindowBasis
import Papers.WP.Proof.External.PoissonRestrictionIndependence
import Mathlib.Probability.HasLaw

noncomputable section
namespace WP.Probability

open MeasureTheory ProbabilityTheory Set
open scoped _root_.Topology NNReal

/-- A genuine product-Poisson law gives independence of the actual coordinate
random variables, with no positivity condition on the rates. -/
theorem iIndepFun_of_hasLaw_productPoisson {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (Z : Ω → Fin d → ℕ) (r : Fin d → ℝ≥0) (hZ : HasLaw Z (productPoissonMeasure r) P) :
    iIndepFun (fun i ω => Z ω i) P := by
  apply (iIndepFun_iff_hasLaw_pi_pi (fun i =>
    (measurePreserving_eval (fun i => ProbabilityTheory.poissonMeasure (r i)) i).hasLaw.comp hZ)).mpr
  exact hZ

/-- Disjoint coordinate blocks of a finite independent family are independent. -/
theorem iIndepFun_indepFun_fin_blocks {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d e : ℕ} (Z : Fin (d + e) → Ω → ℕ)
    (hZ : iIndepFun Z P) (hm : ∀ i, Measurable (Z i)) :
    IndepFun (fun ω (i : Fin d) => Z (Fin.castAdd e i) ω)
      (fun ω (i : Fin e) => Z (Fin.natAdd d i) ω) P := by
  classical
  let S : Finset (Fin (d + e)) := Finset.univ.image (Fin.castAdd e)
  let T : Finset (Fin (d + e)) := Finset.univ.image (Fin.natAdd d)
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro k hkS hkT
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hkS
    obtain ⟨j, _, hji⟩ := Finset.mem_image.mp hkT
    have := congrArg Fin.val hji
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  let a : Fin d → S := fun i => ⟨Fin.castAdd e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let b : Fin e → T := fun i => ⟨Fin.natAdd d i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  exact (hZ.indepFun_finset S T hST hm).comp
    (show Measurable (fun z : S → ℕ => fun i => z (a i)) from by fun_prop)
    (show Measurable (fun z : T → ℕ => fun i => z (b i)) from by fun_prop)

/-- The two actual color restrictions have independent finite count vectors
whenever each color's windows are disjoint. -/
theorem twoColor_disjoint_count_vectors_independent
    (ν μ : Measure ℝ≥0) [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure μ]
    (Q : ProbabilityMeasure (PointMeasure TwoColorSpace))
    (hQ : IsPoissonPointProcessLaw TwoColorSpace (twoColorMeasure ν μ) Q)
    {d e : ℕ} (B : Fin d → RelCompactBorelWindow ℝ≥0)
    (C : Fin e → RelCompactBorelWindow ℝ≥0)
    (hB : DisjointWindows ℝ≥0 B) (hC : DisjointWindows ℝ≥0 C) :
    IndepFun (fun ξ => windowCountVector ℝ≥0 B (twoColorLeftProjection ξ))
      (fun ξ => windowCountVector ℝ≥0 C (twoColorRightProjection ξ)) (Q : Measure _) := by
  let W : Fin (d + e) → RelCompactBorelWindow TwoColorSpace :=
    Fin.addCases (fun i => twoColorLeftWindow (B i)) (fun i => twoColorRightWindow (C i))
  have hd : DisjointWindows TwoColorSpace W := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [W, Fin.addCases_left]
        exact Set.disjoint_image_of_injective Sum.inl_injective (hB (fun h => hij (congrArg _ h)))
      | right j =>
        simp only [W, Fin.addCases_left, Fin.addCases_right]
        exact Set.disjoint_left.mpr (by rintro x ⟨a, ha, rfl⟩ ⟨b, hb, h⟩; cases h)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [W, Fin.addCases_left, Fin.addCases_right]
        exact Set.disjoint_left.mpr (by rintro x ⟨a, ha, rfl⟩ ⟨b, hb, h⟩; cases h)
      | right j =>
        simp only [W, Fin.addCases_right]
        exact Set.disjoint_image_of_injective Sum.inr_injective (hC (fun h => hij (congrArg _ h)))
  have hi := iIndepFun_of_hasLaw_productPoisson (Q : Measure _) (windowCountVector TwoColorSpace W)
    (windowRates TwoColorSpace (twoColorMeasure ν μ) W) (hQ (d + e) W hd)
  have hm (i : Fin (d + e)) : Measurable (fun ξ : PointMeasure TwoColorSpace =>
      windowCountVector TwoColorSpace W ξ i) :=
    pointMeasure_vague_count_measurable (E := TwoColorSpace) (W i)
  have h := iIndepFun_indepFun_fin_blocks (Ω := PointMeasure TwoColorSpace)
    (d := d) (e := e) (Q : Measure (PointMeasure TwoColorSpace))
    (fun i (ξ : PointMeasure TwoColorSpace) => windowCountVector TwoColorSpace W ξ i) hi hm
  have hleft : (fun (ξ : PointMeasure TwoColorSpace) (i : Fin d) => ξ.count TwoColorSpace (W (Fin.castAdd e i))) =
      (fun ξ => windowCountVector ℝ≥0 B (twoColorLeftProjection ξ)) := by
    funext ξ i
    simp only [W, Fin.addCases_left, windowCountVector]
    exact (twoColorLeftProjection_count ξ (B i)).symm
  have hright : (fun (ξ : PointMeasure TwoColorSpace) (i : Fin e) => ξ.count TwoColorSpace (W (Fin.natAdd d i))) =
      (fun ξ => windowCountVector ℝ≥0 C (twoColorRightProjection ξ)) := by
    funext ξ i
    simp only [W, Fin.addCases_right, windowCountVector]
    exact (twoColorRightProjection_count ξ (C i)).symm
  simp only [windowCountVector] at h
  rw [hleft, hright] at h
  exact h

/-- Arbitrary finite families of rational basis windows, including overlapping
windows within one color, have independent count vectors across the two colors. -/
theorem twoColor_basis_count_vectors_independent
    (ν μ : Measure ℝ≥0) [IsLocallyFiniteMeasure ν] [IsLocallyFiniteMeasure μ]
    (Q : ProbabilityMeasure (PointMeasure TwoColorSpace))
    (hQ : IsPoissonPointProcessLaw TwoColorSpace (twoColorMeasure ν μ) Q)
    {d e : ℕ} (B : Fin d → RelCompactBorelWindow ℝ≥0)
    (C : Fin e → RelCompactBorelWindow ℝ≥0)
    (hB : ∀ i, B i ∈ nnrealRationalWindows) (hC : ∀ i, C i ∈ nnrealRationalWindows) :
    IndepFun (fun ξ => windowCountVector ℝ≥0 B (twoColorLeftProjection ξ))
      (fun ξ => windowCountVector ℝ≥0 C (twoColorRightProjection ξ)) (Q : Measure _) := by
  classical
  let : NullSingletonClass (0 : Measure ℝ≥0) := ⟨fun _ => rfl⟩
  obtain ⟨m, D, A, _, hD, hBD⟩ := CountRefinement.exists_disjoint_count_refinement
    (nnrealRationalWindows_basis (0 : Measure ℝ≥0)) B hB
  obtain ⟨n, F, G, _, hF, hCF⟩ := CountRefinement.exists_disjoint_count_refinement
    (nnrealRationalWindows_basis (0 : Measure ℝ≥0)) C hC
  have h := (twoColor_disjoint_count_vectors_independent ν μ Q hQ D F hD hF).comp
    (show Measurable (fun z : Fin m → ℕ => fun i => ∑ j ∈ A i, z j) from
      measurable_of_countable _)
    (show Measurable (fun z : Fin n → ℕ => fun i => ∑ j ∈ G i, z j) from
      measurable_of_countable _)
  convert h using 1
  · funext ξ i
    exact hBD (twoColorLeftProjection ξ) i
  · funext ξ i
    exact hCF (twoColorRightProjection ξ) i

/-- The actual left and right restrictions of an arbitrary sum-space Poisson
point process are independent as random elements of the original vague-Borel
point-measure spaces. -/
theorem twoColorPoissonRestrictionIndependence :
    WP.External.TwoColorPoissonRestrictionIndependence := by
  intro ν μ _ _ Q hQ
  let : NullSingletonClass (0 : Measure ℝ≥0) := ⟨fun _ => rfl⟩
  apply pointMeasure_indepFun_of_basis_count_vectors ℝ≥0 (Q : Measure _)
    twoColorLeftProjection twoColorRightProjection
    twoColorLeftProjection_continuous.measurable twoColorRightProjection_continuous.measurable
    (nnrealRationalWindows_basis (0 : Measure ℝ≥0))
  intro d e B C hB hC
  exact twoColor_basis_count_vectors_independent ν μ Q hQ B C hB hC

end WP.Probability
