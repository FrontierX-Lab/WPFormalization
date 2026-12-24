import Papers.WP.Proof.Spectral.V5ActualLaplacian
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.Local.WeilPetersson.ReferencePants
import Papers.WP.Proof.Spectral.Classical.PantsTopologicalEnds
import Papers.WP.Proof.Spectral.Classical.ActualAnnularExteriorBottom

/-! ONE exact Root-reviewed independent complete-pants spectral-existence
composition. No selected model energy or desired eigenfunction is a field. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.Classical
open Set Function WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Task2.CriticalMoving

/-- The strictly subquarter actual spectrum bottom is an eigenvalue. -/
theorem pants_bottom_eigenvalue :
    ∀ (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
      (hd : DiscreteTopology l.group) (hf : IsCancelSMul l.group ℍ),
      let := hd
      let := hf
      ∀ hGraph : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group),
        Nonempty (OrbitSurface Gamma ≃ₜ PantsInterior) →
        sInf (PartialSpectral.realSpectrum (ActualOperator.laplacian l.group hGraph)) < 1/4 →
        PartialSpectral.IsEigenvalue (ActualOperator.laplacian l.group hGraph)
          (sInf (PartialSpectral.realSpectrum (ActualOperator.laplacian l.group hGraph))) := by
  intro Gamma l hd hf
  dsimp only
  intro hGraph hPants hBottom
  obtain ⟨pants⟩ := hPants
  let Γ := l.group
  let : DiscreteTopology Γ := hd
  let : IsCancelSMul Γ ℍ := hf
  let e := (WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Gamma l).trans pants
  obtain ⟨U, hOpen, hDisj, hCompact, hAnn⟩ := pantsInterior_three_annular_ends
  let V (i : Fin 3) := e ⁻¹' U i
  have hV (i : Fin 3) : IsOpen (V i) := (hOpen i).preimage e.continuous
  have hVD : Pairwise (Disjoint on V) := by
    intro i j hne
    change Disjoint (V i) (V j)
    rw [Set.disjoint_left]
    intro p hi hj
    exact Set.disjoint_left.mp (hDisj hne) hi hj
  have hVK : IsCompact (⋃ i, V i)ᶜ := by
    change IsCompact (⋃ i, e ⁻¹' U i)ᶜ
    rw [← preimage_iUnion, ← preimage_compl]
    exact e.isClosedEmbedding.isCompact_preimage hCompact
  have hVA (i : Fin 3) : Nonempty (WP.ComplexPhaseHomotopy.PuncturedComplex ≃ₜ V i) := by
    obtain ⟨ann⟩ := hAnn i
    let e₀ : V i ≃ₜ U i := e.subtype (fun _ => Iff.rfl)
    exact ⟨ann.trans e₀.symm⟩
  exact actual_bottom_isEigenvalue_of_annular_exterior Γ V hV hVD hVA hVK hGraph hBottom

end WP.V5.Spectral.Classical
