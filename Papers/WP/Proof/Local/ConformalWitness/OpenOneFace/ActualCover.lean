import Papers.WP.Proof.Local.ConformalWitness.OpenOneFace.SetUnions

/-! Original axis points, full original graph coverage and exact signed
complement of the same actual quotient rectangles. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.OpenOneFace

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ChordGerms
open WP.V5.Local.ConformalWitness.ThinTubes WP.V5.Local.ConformalWitness.RootSectors
open WP.V5.Local.ConformalWitness.SectorIndices
open WP.Geometry.HyperbolicGaussBonnet

theorem projected_segment_mem_rectangle_range (Gamma : SurfaceGroup) (a : PSL2)
    (hv : radialVector a ≠ 0) (s t eps : ℝ) (heps : 0 < eps)
    (hB : ∀ p ∈ rectangle s t eps,
      planeCoordinates (radialVector a) hv p ∈ ball (0 : ℂ) 1)
    (u : unitInterval) (hu : (u : ℝ) ∈ Ioo s t) :
    projectedSegment Gamma a u ∈
      range (projection Gamma ∘ liftRectangle (radialVector a) hv s t eps hB) := by
  let p : rectangle s t eps := ⟨((u : ℝ), 0), hu, neg_neg_of_pos heps, heps⟩
  have he : liftRectangle (radialVector a) hv s t eps hB p = segment a u := by
    apply klein_injective
    rw [liftRectangle_klein, klein_segment]
    exact planeCoordinates_zero _ _ _
  exact ⟨p, congrArg (projection Gamma) he⟩

/-- WHOLE rectangle image minus the WHOLE original graph, not just its
zero-section subset, is exactly its two actual signed half-images. -/
theorem rectangle_range_sdiff (Gamma : SurfaceGroup) (a : PSL2)
    (hv : radialVector a ≠ 0) (s t eps : ℝ)
    (hB : ∀ p ∈ rectangle s t eps,
      planeCoordinates (radialVector a) hv p ∈ ball (0 : ℂ) 1)
    (N : Set (OrbitSurface Gamma))
    (hgraph : ∀ p : rectangle s t eps,
      (projection Gamma ∘ liftRectangle (radialVector a) hv s t eps hB) p ∈ N ↔ p.val.2 = 0) :
    let F := projection Gamma ∘ liftRectangle (radialVector a) hv s t eps hB
    range F \ N = (F '' {p | 0 < p.val.2}) ∪ (F '' {p | p.val.2 < 0}) := by
  let F := projection Gamma ∘ liftRectangle (radialVector a) hv s t eps hB
  change range F \ N = _
  ext x
  constructor
  · rintro ⟨⟨p, rfl⟩, hn⟩
    have hy : p.val.2 ≠ 0 := fun he => hn ((hgraph p).mpr he)
    rcases lt_or_gt_of_ne hy with h | h
    · exact Or.inr ⟨p, h, rfl⟩
    · exact Or.inl ⟨p, h, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · refine ⟨mem_range_self p, ?_⟩
      intro hn
      exact (ne_of_gt hp) ((hgraph p).mp hn)
    · refine ⟨mem_range_self p, ?_⟩
      intro hn
      exact (ne_of_lt hp) ((hgraph p).mp hn)

theorem iUnion_fin_four {X : Type*} (T : Fin 4 → Set X) :
    (⋃ j : Fin 4, T j) = T 0 ∪ T 1 ∪ T 2 ∪ T 3 := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    fin_cases j
    · exact Or.inl (Or.inl (Or.inl hj))
    · exact Or.inl (Or.inl (Or.inr hj))
    · exact Or.inl (Or.inr hj)
    · exact Or.inr hj
  · rintro (((h0 | h1) | h2) | h3)
    · exact mem_iUnion.mpr ⟨0, h0⟩
    · exact mem_iUnion.mpr ⟨1, h1⟩
    · exact mem_iUnion.mpr ⟨2, h2⟩
    · exact mem_iUnion.mpr ⟨3, h3⟩

/-- Whole original head/tail portions and the actual middle zero section
cover the original two-circle network by these three REAL images. -/
theorem support_subset_root_two_rectangles (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (R : Set (OrbitSurface Gamma)) (s0 t0 s1 t1 : unitInterval)
    (hv0 : radialVector (a 0) ≠ 0) (hv1 : radialVector (a 1) ≠ 0)
    (eps0 eps1 : ℝ) (heps0 : 0 < eps0) (heps1 : 0 < eps1)
    (hB0 : ∀ p ∈ rectangle s0 t0 eps0,
      planeCoordinates (radialVector (a 0)) hv0 p ∈ ball (0 : ℂ) 1)
    (hB1 : ∀ p ∈ rectangle s1 t1 eps1,
      planeCoordinates (radialVector (a 1)) hv1 p ∈ ball (0 : ℂ) 1)
    (hhead0 : ∀ u, u ≤ s0 → projectedSegment Gamma (a 0) u ∈ R)
    (htail0 : ∀ u, t0 ≤ u → projectedSegment Gamma (a 0) u ∈ R)
    (hhead1 : ∀ u, u ≤ s1 → projectedSegment Gamma (a 1) u ∈ R)
    (htail1 : ∀ u, t1 ≤ u → projectedSegment Gamma (a 1) u ∈ R) :
    (⋃ i : Fin 2, range (projectedSegment Gamma (a i))) ⊆
      (R ∪ range (projection Gamma ∘ liftRectangle (radialVector (a 0)) hv0 s0 t0 eps0 hB0)) ∪
        range (projection Gamma ∘ liftRectangle (radialVector (a 1)) hv1 s1 t1 eps1 hB1) := by
  intro x hx
  obtain ⟨i, u, rfl⟩ := mem_iUnion.mp hx
  fin_cases i
  · by_cases hs : u ≤ s0
    · exact Or.inl (Or.inl (hhead0 u hs))
    · by_cases ht : t0 ≤ u
      · exact Or.inl (Or.inl (htail0 u ht))
      · exact Or.inl (Or.inr (projected_segment_mem_rectangle_range Gamma (a 0) hv0 s0 t0 eps0
          heps0 hB0 u ⟨lt_of_not_ge hs, lt_of_not_ge ht⟩))
  · by_cases hs : u ≤ s1
    · exact Or.inl (Or.inl (hhead1 u hs))
    · by_cases ht : t1 ≤ u
      · exact Or.inl (Or.inl (htail1 u ht))
      · exact Or.inr (projected_segment_mem_rectangle_range Gamma (a 1) hv1 s1 t1 eps1
          heps1 hB1 u ⟨lt_of_not_ge hs, lt_of_not_ge ht⟩)

end WP.V5.Local.ConformalWitness.OpenOneFace
