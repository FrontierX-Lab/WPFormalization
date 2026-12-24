import Papers.WP.Proof.Geometry.ActualTrimmedVarianceRestriction.ActualMetricCollarLevelNull

/-! The literal trimmed-domain boundary is null in the actual upstairs
hyperbolic area. This is derived from finite metric-level nullity and the
original caller's geodesic boundary, not postulated as an H1 premise. -/

noncomputable section

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCollar Axial Axial.Classification Axial.CyclicCoordinates FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking

theorem actual_primitive_trimming_level_null (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] (c : Classes.Primitive Gamma)
    (hi : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (b : ℝ) (hb : Classes.length Gamma c < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    OrbitSurface.area Gamma
      {p | infDist p (Classes.trace Gamma c) = physicalTrimmingRadius (Classes.length Gamma c) b}
        = 0 := by
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  have hdeck : u.deck = deckEquiv Gamma gamma :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  have hgamma := representedAxis_hyperbolic Gamma u gamma hdeck
  have hper := representedAxis_period_eq Gamma u gamma hdeck
  have htrace := representedAxis_projected_trace_eq Gamma u gamma hgamma hdeck
  have hwidth := physical_trimming_outer_unit_lt_standard (Classes.length Gamma c) b
    (Classes.length_pos Gamma c) hb hsmall
  change u.period = translationLength gamma at hper
  change physicalTrimmingRadius u.period b + 1 <
    Real.arsinh (1 / Real.sinh (u.period / 2)) at hwidth
  have hsimple := primitiveLoop_simple_of_period_inj Gamma u hi
  change OrbitSurface.area Gamma
    {p | infDist p (OrbitSurface.projection Gamma '' range u.axis) =
      physicalTrimmingRadius u.period b} = 0
  rw [htrace, hper]
  apply actual_simple_subcollar_level_null Gamma (primitiveLoop Gamma u) hsimple
    (primitiveLift Gamma u) (fun _ => rfl) gamma (primitiveLift_endpoints Gamma u) hgamma
  rw [← hper]
  exact hwidth.le

theorem actual_trimmed_piece_interior_ae (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    ∀ᵐ x : ℍ, x ∈ actualTrimmedPieceDomain Gamma F z b →
      x ∈ interior (actualTrimmedPieceDomain Gamma F z b) := by
  have hno (c : ↥F) : ∀ᵐ x : ℍ,
      infDist (OrbitSurface.projection Gamma x) (Classes.trace Gamma c.val) ≠
        physicalTrimmingRadius (Classes.length Gamma c.val) b := by
    have hzero := actual_primitive_trimming_level_null Gamma c.val (hs c.val c.property)
      b (hb c.val c.property) hsmall
    have hq : ∀ᵐ p ∂OrbitSurface.area Gamma,
        infDist p (Classes.trace Gamma c.val) ≠
          physicalTrimmingRadius (Classes.length Gamma c.val) b :=
      measure_eq_zero_iff_ae_notMem.mp hzero
    exact orbit_projection_ae Gamma
      (P := fun p => infDist p (Classes.trace Gamma c.val) ≠
        physicalTrimmingRadius (Classes.length Gamma c.val) b) hq
  have hall := (ae_all_iff.mpr hno)
  have hbd := measure_eq_zero_iff_ae_notMem.mp (frontier_volume_zero (pieceDomain Gamma F z)
    (pieceDomain_locallyGeodesicBoundary Gamma F hs hd z hz))
  filter_upwards [hall, hbd] with x hx hbd
  intro hmem
  have hxI : x ∈ interior (pieceDomain Gamma F z) := by
    by_contra hn
    exact hbd ⟨subset_closure hmem.1, hn⟩
  let V : Set ℍ := ⋂ c ∈ F,
    {y | physicalTrimmingRadius (Classes.length Gamma c) b <
      infDist (OrbitSurface.projection Gamma y) (Classes.trace Gamma c)}
  have hV : IsOpen V := isOpen_biInter_finset fun c _ =>
    isOpen_lt continuous_const
      ((continuous_infDist_pt _).comp (OrbitSurface.continuous_projection Gamma))
  have hxV : x ∈ V := by
    refine mem_iInter.mpr fun c => mem_iInter.mpr fun hc => ?_
    have hn : ¬infDist (OrbitSurface.projection Gamma x) (Classes.trace Gamma c) <
        physicalTrimmingRadius (Classes.length Gamma c) b := by
      intro h
      exact hmem.2 (mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨hc, h⟩⟩)
    exact lt_of_le_of_ne (le_of_not_gt hn) (hx ⟨c, hc⟩).symm
  have hsub : V ⊆ OrbitSurface.projection Gamma ⁻¹' actualTrimmedAmbient Gamma F b := by
    intro y hy hbad
    obtain ⟨c, hc⟩ := mem_iUnion.mp hbad
    obtain ⟨hc, hbad⟩ := mem_iUnion.mp hc
    have hstrict := mem_iInter.mp (mem_iInter.mp hy c) hc
    change infDist (OrbitSurface.projection Gamma y) (Classes.trace Gamma c) <
      physicalTrimmingRadius (Classes.length Gamma c) b at hbad
    exact (lt_asymm hstrict hbad)
  rw [actualTrimmedPieceDomain, interior_inter]
  exact ⟨hxI, mem_interior.mpr ⟨V, hsub, hV, hxV⟩⟩

theorem actual_trimmed_piece_frontier_volume_zero (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    volume (frontier (actualTrimmedPieceDomain Gamma F z b)) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [actual_trimmed_piece_interior_ae Gamma F hs hd z hz b hb hsmall] with x hx
  intro hfront
  have hmem : x ∈ actualTrimmedPieceDomain Gamma F z b := by
    have hcl := hfront.1
    rwa [(actualTrimmedPieceDomain_closed Gamma F z b).closure_eq] at hcl
  exact hfront.2 (hx hmem)

end WP.V5.Stage1.FermiCollar
