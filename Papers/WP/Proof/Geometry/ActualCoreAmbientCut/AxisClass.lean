import Papers.WP.Proof.Geometry.ActualConvexBoundaryPrimitiveClasses

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreAmbientCut
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge Axial Axial.Classification WP.Geometry.HyperbolicBoundary

/-- Coincident genuine primitive axes up to an actual deck translate
represent the same original unoriented primitive class. Full primitive
periods and the orientation-reversing alternative are retained. -/
theorem class_eq_of_translated_axis (Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (u v : WP.External.HyperbolicPacking.PrimitiveAxis (DeckGroup Δ) univ) (b : Δ)
    (htranslate : ∀ x ∈ range v.axis, b • x ∈ range u.axis) :
    Classes.classOf Δ u = Classes.classOf Δ v := by
  let γ := (deckEquiv Δ).symm u.deck
  let δ := (deckEquiv Δ).symm v.deck
  have hdu : u.deck = deckEquiv Δ γ := ((deckEquiv Δ).apply_symm_apply u.deck).symm
  have hdv : v.deck = deckEquiv Δ δ := ((deckEquiv Δ).apply_symm_apply v.deck).symm
  have hγ := representedAxis_hyperbolic Δ u γ hdu
  have hδ := representedAxis_hyperbolic Δ v δ hdv
  let P := conjugator γ hγ
  let R := conjugator δ hδ
  have hru : range u.axis = range (conjugateAxis P) := representedAxis_range_eq Δ u γ hγ hdu
  have hrv : range v.axis = range (conjugateAxis R) := representedAxis_range_eq Δ v δ hδ hdv
  let M : SL(2, ℝ) := P⁻¹ * b * R
  have hdiam : ∀ t : unitInterval, (axisCurve M t).im = 0 := by
    apply diameter_of_axis_range
    intro r
    have hr : conjugateAxis R r ∈ range v.axis := hrv.symm ▸ mem_range_self r
    obtain ⟨w, hw⟩ := hru ▸ htranslate _ hr
    refine ⟨w, ?_⟩
    simpa only [M, conjugateAxis, mul_smul, inv_smul_smul, Subgroup.smul_def] using
      congrArg (fun x : ℍ => P⁻¹ • x) hw
  have hpγ : ∀ η : Δ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ := by
    intro η m hm he
    apply u.primitive (deckEquiv Δ η) m hm
    rw [← map_pow, he, ← hdu]
  have hpδ : ∀ η : Δ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ δ := by
    intro η m hm he
    apply v.primitive (deckEquiv Δ η) m hm
    rw [← map_pow, he, ← hdv]
  obtain ⟨a, ha | ha⟩ := FreeLoops.conjugateOrInverse_of_coincident_axes
    Δ γ δ hγ hδ hpγ hpδ b hdiam
  · apply (Classes.class_eq_iff Δ u v).mpr
    refine ⟨deckEquiv Δ a, Or.inl ?_⟩
    rw [hdu, hdv, ha, map_mul, map_mul, map_inv]
  · apply (Classes.class_eq_iff Δ u v).mpr
    refine ⟨deckEquiv Δ a, Or.inr ?_⟩
    rw [hdu, hdv, ha, map_mul, map_mul, map_inv, map_inv]

end WP.V5.Stage1.CoreAmbientCut
