import Papers.WP.Proof.Geometry.ActualReflectionPhysicalEndCatalogue

/-! Actual genus-zero reflection pants with the entire original
labelled cusp and geodesic-boundary stock. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Matrix Topology
open Set

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

/-- Every prescribed triple with a positive boundary is realized by an
actual genus-zero core of area (2\pi). Its labelled length-zero ends are the
actual cusp classes and its labelled positive ends are all actual primitive
boundary curves, with precisely the prescribed lengths. -/
theorem exists_prescribed_pants_physical_stock
    (ell₀ ell₁ ell₂ : ℝ) (h₀ : 0 < ell₀) (h₁ : 0 ≤ ell₁) (h₂ : 0 ≤ ell₂) :
    let L : Fin 3 → ℝ := ![ell₀, ell₁, ell₂]
    ∃ (Γ : Subgroup SL(2, ℝ)) (f : FreeGroup Bool ≃* Γ),
      ∃ _ : DiscreteTopology Γ, ∃ _ : IsCancelSMul Γ ℍ,
      let C := CoreCover.coreDomain (effectiveReflectionDeck Γ)
      ∃ B : WP.External.HyperbolicPacking.BorderedGeometry.{0, 0},
        B.surface.domain = C ∧ B.surface.Γ = DeckGroup Γ ∧ B.genus = 0 ∧
        B.negativeEuler = 1 ∧ B.surface.area univ = ENNReal.ofReal (2 * Real.pi) ∧
        (∃ e₀ : {i : Fin 3 // L i = 0} ≃ ParabolicCuspClass Γ,
          ∀ i, ∃ γ : primitiveParabolics Γ, γ.val = f (prescribedPantsEndWords i.val) ∧
            e₀ i = Quotient.mk (parabolicCuspSetoid Γ) γ) ∧
        (∃ eP : {i : Fin 3 // 0 < L i} ≃ BoundaryPrimitiveClass Γ C,
          ∀ i, Classes.length Γ (eP i).val = L i ∧
            ∃ (h : 2 < |Matrix.trace (f (prescribedPantsEndWords i.val)).val.val|)
              (hp : ∀ (g : Γ) (m : ℕ), 2 ≤ m → g ^ m ≠ f (prescribedPantsEndWords i.val)),
              (eP i).val = Classes.classOf Γ (primitiveAxis Γ _ h hp)) := by
  let L : Fin 3 → ℝ := ![ell₀, ell₁, ell₂]
  have hL (i : Fin 3) : 0 ≤ L i := by
    fin_cases i
    · exact h₀.le
    · exact h₁
    · exact h₂
  obtain ⟨Γ, f, hD, hF, hLabels, B, hDom, hGrp, hEuler, hArea, hCusps, hBounds,
    hGenus, hEnds⟩ := exists_prescribed_pants_marked_core ell₀ ell₁ ell₂ h₀ h₁ h₂
  let : DiscreteTopology Γ := hD
  let : IsCancelSMul Γ ℍ := hF
  have hTotal : Nat.card (ParabolicCuspClass Γ) +
      Nat.card (ConnectedComponents
        (boundary Γ (CoreCover.coreDomain (effectiveReflectionDeck Γ)))) = 3 := by
    rwa [← hCusps, ← hBounds]
  obtain ⟨e₀, eP, hCusp, hBoundary⟩ := effectiveReflectionDeck_physical_end_catalogue Γ f L hL
    (fun i => (hLabels i).1) (fun i => (hLabels i).2.2.2.1) (fun i => (hLabels i).2.2.2.2) hTotal
  refine ⟨Γ, f, hD, hF, B, hDom, hGrp, hGenus, hEuler, hArea, ⟨e₀, hCusp⟩, ⟨eP, ?_⟩⟩
  intro i
  obtain ⟨h, hClass⟩ := hBoundary i
  let hp := (hLabels i.val).2.2.2.1
  refine ⟨?_, h, hp, hClass⟩
  rw [hClass, Classes.length_classOf]
  change translationLength (f (prescribedPantsEndWords i.val)) = L i.val
  exact (hLabels i.val).2.1 i.property

end WP.V5.Local.BorderedSource
