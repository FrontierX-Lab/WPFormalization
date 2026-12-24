import Papers.WP.Proof.Local.GenuineCutModuli.Objects
import Papers.WP.Proof.Local.WeilPetersson.ActualLabelledFrickeCoreBoundary
import Papers.WP.Proof.Geometry.CofiniteDeckNoncyclic
import Papers.WP.Proof.External.FiniteAreaFuchsianFiniteGeneration
import Papers.WP.Proof.Local.WeilPetersson.FrickeCoreCalibrationTargets
import Papers.WP.Proof.Local.FullWordCut.AxisSets
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! Read all actual frontier points in the positive labels of the
original marked Fricke source. The existing complete boundary system
provides the trace, then the same PSL quotient recovers its physical lift. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.CoreCover
open WP.V5.Local.FN WP.V5.GenuineChildCut
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreMarking WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel.ConvexDomain

/-- Every frontier point belongs to a deck translate of an original
positive peripheral axis, for the same represented piece and the same
physical quotient. Conjugating or inverting the primitive representative
preserves the original positive label. -/
theorem actual_marked_reference_cuff_frontier_of_lift {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : FN.PeripheralSystem R.val n) (L : Fin n → ℝ) (ρ : MarkedRepresentation P L)
    (l : SL2Lift (Deck (markedImage ρ))) :
    let Γ := markedImage ρ
    LocallyGeodesicBoundary (coreDomain (Deck Γ)) ∧
      ∀ z ∈ frontier (coreDomain (Deck Γ)),
        ∃ i : {i : Fin n // 0 < L i}, ∃ a : Deck Γ,
          ∃ y ∈ axisSet (ρ.val.hom (P.generator i.val)), (a : PSL2) • y = z := by
  let Γ := markedImage ρ
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  have hFG := WP.V5.SignedWPPointGap.markedImage_fg_of_reference P L ρ
    (WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated R.val
      R.property.2)
  have hNC := WP.V5.SignedWPPointGap.markedImage_noncyclic_of_reference P L ρ
    (deck_not_isCyclic_of_finite_area R.val R.property.2)
  refine ⟨(FGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hFG hNC).2.1,?_⟩
  change ∀ z ∈ frontier (coreDomain (Deck Γ)),
    ∃ i : {i : Fin n // 0 < L i}, ∃ a : Deck Γ,
      ∃ y ∈ axisSet (ρ.val.hom (P.generator i.val)), (a : PSL2) • y = z
  intro z hz
  obtain ⟨β, labels, hLabel⟩ :=
    WP.V5.Local.WeilPetersson.actual_labelled_fricke_core_boundary_of_peripheral P L ρ hFG hNC l
  let p : CoreBoundary Γ := ⟨projection Γ z,z,hz,rfl⟩
  obtain ⟨j,w,hw,hProj⟩ := β.trace_cover p
  obtain ⟨i,rfl⟩ := labels.surjective j
  have hEq : projection Γ w = projection Γ z := hProj
  obtain ⟨a,ha⟩ := (projection_eq_iff Γ w z).mp hEq
  let ax := β.axis (labels i)
  have hAxis : w ∈ axisSet (ax.deck : PSL2) := by
    rw [axisSet_eq_range (ax.deck : PSL2) ax.axis ax.isometry ax.period ax.period_pos ax.translates]
    exact hw
  obtain ⟨b,hMatch⟩ := (hLabel i).2
  let g₀ := ρ.val.hom (P.generator i.val)
  have hImage : w ∈ (fun y : ℍ => (b : PSL2) • y) '' axisSet g₀ := by
    rcases hMatch with h | h
    · change (ax.deck : PSL2) = (b : PSL2) * g₀ * (b : PSL2)⁻¹ at h
      simpa only [h,WP.V5.Local.FullWordCut.axisSet_conjugate] using hAxis
    · change (ax.deck : PSL2) = (b : PSL2) * g₀⁻¹ * (b : PSL2)⁻¹ at h
      simpa only [h,WP.V5.Local.FullWordCut.axisSet_conjugate,WP.V5.Local.FullWordCut.axisSet_inv] using hAxis
  obtain ⟨y,hy,rfl⟩ := hImage
  refine ⟨i,a*b,y,hy,?_⟩
  change ((a : PSL2) * (b : PSL2)) • y = z
  rw [mul_smul]
  exact ha

end WP.V5.Stage1.DisjointCarriers
