import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialL2

/-! The actual quotient trial gives a complex-linear map into the ORIGINAL
ambient L2 space. Its true constant mode is preserved, including on the
removed waist traces; it is not silently projected onto mean-zero functions. -/

noncomputable section
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicCompactCore
open Axial Axial.Classification Axial.CyclicCoordinates
open WP.External.ShortLoopStraighteningGeometry

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F,
      InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
        (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))

def actualGlobalStarTrialL2Map (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (R : F → ℝ) (hR : ∀ c, 0 < R c) :
    (Components Gamma F → ℂ) →ₗ[ℂ] Lp ℂ 2 (OrbitSurface.area Gamma) where
  toFun a := (actualGlobalStarTrial_memLp Gamma F hs hd hf R hR a).toLp
    (actualGlobalStarTrial Gamma F hs hd R a)
  map_add' a b := by
    exact (MemLp.toLp_congr (actualGlobalStarTrial_memLp Gamma F hs hd hf R hR (a + b))
      ((actualGlobalStarTrial_memLp Gamma F hs hd hf R hR a).add
        (actualGlobalStarTrial_memLp Gamma F hs hd hf R hR b))
      (Filter.Eventually.of_forall (congrFun ((actualGlobalStarTrialMap Gamma F hs hd R).map_add
        a b)))).trans (MemLp.toLp_add _ _)
  map_smul' t a := by
    exact (MemLp.toLp_congr (actualGlobalStarTrial_memLp Gamma F hs hd hf R hR (t • a))
      ((actualGlobalStarTrial_memLp Gamma F hs hd hf R hR a).const_smul t)
      (Filter.Eventually.of_forall (congrFun ((actualGlobalStarTrialMap Gamma F hs hd R).map_smul
        t a)))).trans (MemLp.toLp_const_smul t _)

omit F hs hd in
theorem actualPrimitiveEmbeddedHarmonic_diagonal (c : Classes.Primitive Gamma)
    (hi : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (R : ℝ) (p : ℂ) (x : classCollar Gamma c) :
    actualPrimitiveEmbeddedHarmonic Gamma c hi R p p x = p := by
  let := cyclic_discreteTopology (classDeck Gamma c) (classDeck_hyperbolic Gamma c)
  have hcyc : ∀ y : OrbitSurface (Subgroup.zpowers (classDeck Gamma c)),
      actualCyclicHarmonicTrial (classDeck Gamma c) (classDeck_hyperbolic Gamma c) R p p y = p := by
    intro y
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers (classDeck Gamma c)) y
    exact clampedComplexHarmonic_diagonal R p _
  unfold actualPrimitiveEmbeddedHarmonic actualEmbeddedHarmonicTrial
  exact hcyc _

omit hs hd [IsCancelSMul Gamma ℍ] in
theorem actual_cutTrace_covered_by_classCollars :
    cutTrace Gamma F ⊆ ⋃ c : F, classCollar Gamma c.val := by
  rintro x ⟨c, hc, hxc⟩
  apply mem_iUnion_of_mem (⟨c, hc⟩ : F)
  change infDist x (Classes.trace Gamma c) < _
  rw [infDist_zero_of_mem hxc]
  exact Real.arsinh_pos_iff.mpr (one_div_pos.mpr
    (Real.sinh_pos_iff.mpr (half_pos (Classes.length_pos Gamma c))))

theorem actualGlobalStarTrial_constant (R : F → ℝ) (p : ℂ) :
    actualGlobalStarTrial Gamma F hs hd R (fun _ => p) = fun _ => p := by
  classical
  funext x
  by_cases hc : ∃ c : F, x ∈ classCollar Gamma c.val
  · obtain ⟨c, hc⟩ := hc
    rw [actualGlobalStarTrial_on_collar Gamma F hs hd R (fun _ => p) c ⟨x, hc⟩]
    exact actualPrimitiveEmbeddedHarmonic_diagonal Gamma c.val (hs c.val c.property) (R c) p _
  · rw [actualGlobalStarTrial_outside_collars Gamma F hs hd R (fun _ => p) x
      (by simpa only [not_exists] using hc)]
    have hx : x ∈ complement Gamma F := fun hcut =>
      hc (mem_iUnion.mp (actual_cutTrace_covered_by_classCollars Gamma F hcut))
    exact dite_eq_left hx

end WP.V5.Stage1.FermiCollar
