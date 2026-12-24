import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialBorel

/-! Finite total area and the actual finite cut-component theorem imply
L2 membership of the CONSTRUCTED global quotient trial. The bounded collar
profile is proved directly; no L2 or trial-map property is a supplied field. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicCompactCore
open Axial Axial.Classification Axial.CyclicCoordinates

theorem clampedComplexHarmonic_bounded (R : ℝ) (hR : 0 < R) (p q : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖clampedComplexHarmonic R p q x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    ((contDiff_complexHarmonicRadial R p q).continuous.norm.continuousOn)
  refine ⟨max 0 (max ‖p‖ (max ‖q‖ C)), le_max_left _ _, ?_⟩
  intro x
  by_cases hL : x.1 ≤ -R
  · rw [clampedComplexHarmonic_left R hR p q x hL]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · by_cases hU : R ≤ x.1
    · rw [clampedComplexHarmonic_right R hR p q x hU]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have hm : clampedComplexHarmonic R p q x = complexHarmonicRadial R p q x.1 := by
        simp only [clampedComplexHarmonic, cylinderGlue,
          ite_eq_left (le_of_lt (not_le.mp hU)), ite_eq_right hL, complexHarmonicCylinder]
      rw [hm]
      exact (hC (mem_image_of_mem _ ⟨(not_le.mp hL).le, (not_le.mp hU).le⟩)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

theorem actualPrimitiveEmbeddedHarmonic_bounded (c : Classes.Primitive Gamma)
    (hs : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (R : ℝ) (hR : 0 < R) (p q : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖actualPrimitiveEmbeddedHarmonic Gamma c hs R p q x‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := clampedComplexHarmonic_bounded R hR p q
  refine ⟨C, hC, ?_⟩
  intro x
  let := cyclic_discreteTopology (classDeck Gamma c) (classDeck_hyperbolic Gamma c)
  unfold actualPrimitiveEmbeddedHarmonic actualEmbeddedHarmonicTrial
  have hc : ∀ y : OrbitSurface (Subgroup.zpowers (classDeck Gamma c)),
      ‖actualCyclicHarmonicTrial (classDeck Gamma c)
        (classDeck_hyperbolic Gamma c) R p q y‖ ≤ C := by
    intro y
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers (classDeck Gamma c)) y
    exact hb (axialFermiChart (classDeck Gamma c) (classDeck_hyperbolic Gamma c) z)
  exact hc _

variable (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

theorem actualGlobalStarTrial_bounded (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (R : F → ℝ) (hR : ∀ c, 0 < R c) (a : Components Gamma F → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖actualGlobalStarTrial Gamma F hs hd R a x‖ ≤ C := by
  classical
  let := finite_components Gamma F hf hs hd
  let := Fintype.ofFinite (Components Gamma F)
  choose B hB hbound using fun c : F => actualPrimitiveEmbeddedHarmonic_bounded Gamma
    c.val (hs c.val c.property) (R c) (hR c)
      (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1))
      (a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1))
  let A : ℝ := ∑ v : Components Gamma F, ‖a v‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpiece (v : Components Gamma F) : ‖a v‖ ≤ A :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ v)
  have hsum : 0 ≤ ∑ c : F, B c := Finset.sum_nonneg fun c _ => hB c
  refine ⟨A + ∑ c : F, B c, add_nonneg hA hsum, ?_⟩
  intro x
  by_cases hc : ∃ c : F, x ∈ classCollar Gamma c.val
  · obtain ⟨c, hc⟩ := hc
    rw [actualGlobalStarTrial_on_collar Gamma F hs hd R a c ⟨x, hc⟩]
    exact (hbound c ⟨x, hc⟩).trans ((Finset.single_le_sum (fun c _ => hB c)
      (Finset.mem_univ c)).trans (le_add_of_nonneg_left hA))
  · rw [actualGlobalStarTrial_outside_collars Gamma F hs hd R a x
      (by simpa only [not_exists] using hc)]
    by_cases hx : x ∈ complement Gamma F
    · simp only [actualCoreBaseline, dite_eq_left hx]
      exact (hpiece _).trans
        (le_add_of_nonneg_right hsum)
    · simp only [actualCoreBaseline, dite_eq_right hx, norm_zero]
      exact add_nonneg hA hsum

theorem actualGlobalStarTrial_memLp (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (R : F → ℝ) (hR : ∀ c, 0 < R c) (a : Components Gamma F → ℂ) :
    MemLp (actualGlobalStarTrial Gamma F hs hd R a) 2 (OrbitSurface.area Gamma) := by
  let : IsFiniteMeasure (OrbitSurface.area Gamma) := ⟨lt_top_iff_ne_top.mpr hf⟩
  obtain ⟨C, _, hC⟩ := actualGlobalStarTrial_bounded Gamma F hs hd hf R hR a
  exact MemLp.of_bound (actualGlobalStarTrial_measurable Gamma F hs hd R hR a).aestronglyMeasurable
    C (Filter.Eventually.of_forall hC)

end WP.V5.Stage1.FermiCollar
