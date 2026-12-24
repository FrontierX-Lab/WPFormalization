import Papers.WP.Proof.Local.ConformalWitness.EdgeCharts.SupportCover

/-! A real finite cover by the constructed original support charts.
No Borel selector or regular-neighborhood conclusion is claimed. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.EdgeCharts

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.Geometry.HyperbolicGaussBonnet

/-- Compactness extracts finitely many of the actual native root/edge charts.
The center, target, original projection and complete point graphs are retained. -/
theorem exists_finite_support_charts (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) :
    let S : Set (OrbitSurface Gamma) := ⋃ i : Fin 2, range (projectedSegment Gamma (a i))
    ∃ E : S → OpenPartialHomeomorph ℍ (OrbitSurface Gamma),
      ∃ U : S → Set (OrbitSurface Gamma), ∃ T : Finset S,
        S ⊆ ⋃ x ∈ T, U x ∧ ∀ x ∈ T,
          projection Gamma = E x ∧ IsOpen (U x) ∧ x.val ∈ U x ∧ U x ⊆ (E x).target ∧
          ((x.val = root Gamma ∧ klein ((E x).symm x.val) = 0 ∧
            ∀ y ∈ U x, y ∈ S ↔ ∃ j : Fin 2, ∃ s : unitInterval,
              klein ((E x).symm y) = (s : ℝ) • radialVector (a j) ∨
              klein ((E x).symm y) = (s : ℝ) • radialVector (a j)⁻¹) ∨
          ∃ i : Fin 2, ∃ t : unitInterval, t ∈ Ioo (0 : unitInterval) 1 ∧
            projectedSegment Gamma (a i) t = x.val ∧
            klein ((E x).symm x.val) = (t : ℝ) • radialVector (a i) ∧
            ∀ y ∈ U x, y ∈ S ↔ ∃ s : unitInterval,
              klein ((E x).symm y) = (s : ℝ) • radialVector (a i)) := by
  classical
  let S : Set (OrbitSurface Gamma) := ⋃ i : Fin 2, range (projectedSegment Gamma (a i))
  choose E U hpi hU hmem hUT hgraph using fun x : S =>
    exists_support_chart Gamma a ha hf hcross x.val x.property
  have hcover : S ⊆ ⋃ x : S, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨T, hT⟩ := (support_isCompact Gamma a).elim_finite_subcover U hU hcover
  refine ⟨E, U, T, hT, ?_⟩
  intro x _
  exact ⟨hpi x, hU x, hmem x, hUT x, hgraph x⟩

end WP.V5.Local.ConformalWitness.EdgeCharts
