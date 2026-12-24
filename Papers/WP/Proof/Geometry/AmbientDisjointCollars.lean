import Papers.WP.Proof.Geometry.DistinctSimpleAxisSeparation

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Metric
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel Axial Classification

theorem projection_image_translated_range (Γ : Subgroup SL(2, ℝ))
    (b : Γ) (a : ℝ → ℍ) :
    OrbitSurface.projection Γ '' range (fun t => (b : SL(2, ℝ)) • a t) =
      OrbitSurface.projection Γ '' range a := by
  rw [← range_comp, ← range_comp]
  congr 1
  funext t
  exact OrbitSurface.projection_smul Γ b (a t)

/-- The sharp distance bound descends to the actual quotient metric. The
deck translate attaining quotient distance is treated with its actual
translated lift of the original second simple loop. -/
theorem simple_lifts_projected_axis_separation (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (F G : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (hG : ∀ t, OrbitSurface.projection Γ (G t) = g.map t)
    (γ δ : Γ) (hendF : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hendG : G 1 = (δ : SL(2, ℝ)) • G 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (hd : Disjoint (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ))
      (OrbitSurface.projection Γ '' range (hyperbolicAxis δ hδ)))
    (s t : ℝ) :
    Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)) +
        Real.arsinh (1 / Real.sinh (translationLength (δ : SL(2, ℝ)) / 2)) ≤
      dist (OrbitSurface.projection Γ (hyperbolicAxis γ hγ s))
        (OrbitSurface.projection Γ (hyperbolicAxis δ hδ t)) := by
  obtain ⟨b, hb⟩ := OrbitSurface.exists_dist_projection_eq Γ
    (hyperbolicAxis γ hγ s) (hyperbolicAxis δ hδ t)
  let G' : C(unitInterval, ℍ) := ⟨fun t => (b : SL(2, ℝ)) • G t,
    (isometry_smul ℍ (b : SL(2, ℝ))).continuous.comp G.continuous⟩
  let δ' : Γ := b * δ * b⁻¹
  have hG' (t : unitInterval) : OrbitSurface.projection Γ (G' t) = g.map t := by
    change OrbitSurface.projection Γ (b • G t) = _
    rw [OrbitSurface.projection_smul Γ b]
    exact hG t
  have hendG' : G' 1 = (δ' : SL(2, ℝ)) • G' 0 := by
    change (b : SL(2, ℝ)) • G 1 =
      ((b : SL(2, ℝ)) * δ * (b : SL(2, ℝ))⁻¹) • ((b : SL(2, ℝ)) • G 0)
    rw [hendG]
    simp only [mul_smul, inv_smul_smul]
  have hδ' : 2 < |Matrix.trace (δ' : SL(2, ℝ)).val| := by
    change 2 < |Matrix.trace ((b : SL(2, ℝ)) * δ * (b : SL(2, ℝ))⁻¹).val|
    rw [trace_conjugate]
    exact hδ
  have hrange : range (hyperbolicAxis δ' hδ') =
      range (fun u => (b : SL(2, ℝ)) • hyperbolicAxis δ hδ u) :=
    range_hyperbolicAxis_conjugate δ b hδ hδ'
  have himage : OrbitSurface.projection Γ '' range (hyperbolicAxis δ' hδ') =
      OrbitSurface.projection Γ '' range (hyperbolicAxis δ hδ) := by
    rw [hrange, projection_image_translated_range]
  have hd' : Disjoint (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ))
      (OrbitSurface.projection Γ '' range (hyperbolicAxis δ' hδ')) := by
    rw [himage]
    exact hd
  have hz : (b : SL(2, ℝ)) • hyperbolicAxis δ hδ t ∈ range (hyperbolicAxis δ' hδ') := by
    rw [hrange]
    exact mem_range_self t
  obtain ⟨u, hu⟩ := hz
  have hsep := simple_lifts_axis_separation Γ f g hf hg F G' hF hG' γ δ' hendF hendG'
    hγ hδ' hd' s u
  have hL : translationLength (δ' : SL(2, ℝ)) = translationLength (δ : SL(2, ℝ)) :=
    translationLength_conjugate δ b
  rw [hL, hu] at hsep
  rw [hb]
  exact hsep

/-- Two disjoint genuine projected axes represented by original simple
loops have disjoint standard open collars in the actual quotient metric. -/
theorem simple_lifts_standard_collars_disjoint (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (F G : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (hG : ∀ t, OrbitSurface.projection Γ (G t) = g.map t)
    (γ δ : Γ) (hendF : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hendG : G 1 = (δ : SL(2, ℝ)) • G 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (hd : Disjoint (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ))
      (OrbitSurface.projection Γ '' range (hyperbolicAxis δ hδ))) :
    Disjoint
      {p | infDist p (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) <
        Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))}
      {p | infDist p (OrbitSurface.projection Γ '' range (hyperbolicAxis δ hδ)) <
        Real.arsinh (1 / Real.sinh (translationLength (δ : SL(2, ℝ)) / 2))} := by
  apply disjoint_infDist_tubes_of_separation _ _
    ((range_nonempty _).image _) ((range_nonempty _).image _)
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ _ ⟨_, ⟨t, rfl⟩, rfl⟩
  exact simple_lifts_projected_axis_separation Γ f g hf hg F G hF hG γ δ hendF hendG
    hγ hδ hd s t

end WP.Geometry.HyperbolicCollar
