import Papers.WP.Proof.Geometry.CuspOpeningActualCoreCutoff
import Papers.WP.Proof.Local.ActualNativeCutFibre.Effective

/-! A cutoff certified on the actual positive WP core is carried to the
same native cut piece used by the original ambient variational argument.
The group's inherited lift is the literal `pieceGroup`. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
universe u

namespace WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.ActualCutFibre WP.V5.Spectral.QuotientConjugacyProof
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- The full native cutoff transfers from the actual fixed-cut holonomy
coordinates, including when their original surface record is universe-lifted.
The group and domain specifications are those of the same true finite cut. -/
theorem has_opening_cutoff_of_actual_cut_coordinates
    (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (F : Finset (Classes.Primitive l.group)) (z : ℍ)
    (S : QuotientSurface.{u})
    (hΓ : sourceDeck S = (cutSurface Gamma l F z).val.group)
    (hD : S.domain = pieceDomain l.group F z)
    (Lambda : SurfaceGroup) (C : CoreCoordinateRealization S Lambda) (a E : ℝ≥0∞)
    (h : HasActualCoreOpeningCutoff Lambda a E) :
    HasOpeningCutoff (pieceGroup l.group F z)
      (OrbitSurface.projection (pieceGroup l.group F z) '' pieceDomain l.group F z) a E := by
  let K := cutSurface Gamma l F z
  have hC : Lambda.val.group.map (MulAut.conj C.coordinate).toMonoidHom = K.val.group := by
    rw [← hΓ,sourceDeck,C.group_eq,Subgroup.comap_map_eq_self_of_injective pslToIsometryHom_injective]
  have hCore : CoreCover.coreDomain K.val.group = pieceDomain l.group F z :=
    (conjugate_coreDomain Lambda K C.coordinate hC).trans (C.domain_eq.symm.trans hD)
  have hNative := (has_actual_core_opening_cutoff_conjugacy_iff Lambda K C.coordinate hC _ _).mp h
    (cutLift Gamma l F z)
  rw [hCore] at hNative
  have transfer (D : Subgroup SL(2,ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]
      (he : D = pieceGroup l.group F z)
      (hh : HasOpeningCutoff D (OrbitSurface.projection D '' pieceDomain l.group F z) a E) :
      HasOpeningCutoff (pieceGroup l.group F z)
        (OrbitSurface.projection (pieceGroup l.group F z) '' pieceDomain l.group F z) a E := by
    subst D
    exact hh
  let _ : IsCancelSMul K.val.group ℍ :=
    WP.V5.Stage1.CoherentLift.native_free_of_torsionFree K.val.group K.property.2
  let _ := WP.V5.Stage1.CoherentLift.lift_discrete K.val.group (cutLift Gamma l F z)
  let _ := WP.V5.Stage1.CoherentLift.lift_free K.val.group (cutLift Gamma l F z)
  exact transfer (cutLift Gamma l F z).group (cutLift_group Gamma l F z) hNative

/-- The spectral trial uses area on the original open component and a
whole-waist plateau. Both follow from the intrinsic closed-core screen. -/
theorem opened_cutoff_trial_data
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (a E : ℝ≥0∞)
    (h : HasOpeningCutoff (pieceGroup Δ F z)
      (OrbitSurface.projection (pieceGroup Δ F z) '' pieceDomain Δ F z) a E) :
    ∃ φ : OrbitSurface (pieceGroup Δ F z) → ℝ,
      Continuous φ ∧ LocallyLipschitzOn upperPlane (originalRealLift (pieceGroup Δ F z) φ) ∧
      (∀ q, φ q ∈ Icc (0:ℝ) 1) ∧
      (∃ W : Set (OrbitSurface (pieceGroup Δ F z)), IsOpen W ∧
        (∀ x ∈ frontier (pieceDomain Δ F z), OrbitSurface.projection (pieceGroup Δ F z) x ∈ W) ∧
        EqOn φ 1 W) ∧
      OrbitSurface.area (pieceGroup Δ F z) (componentOrbitImage Δ F z ∩ Function.support φ) ≤ a ∧
      weakEnergy (pieceGroup Δ F z) (fun q => (φ q:ℂ)) ≤ E := by
  let J := pieceGroup Δ F z
  obtain ⟨φ,hCont,hLip,hR,⟨W,hW,hFront,hOne⟩,hA,hEn⟩ := h
  refine ⟨φ,hCont,hLip,hR,⟨W,hW,?_,hOne⟩,?_,hEn⟩
  · intro x hx
    apply hFront
    have he := ConvexDomain.preimage_frontier J (pieceDomain Δ F z) (pieceDomain_invariant Δ F z)
    change x ∈ OrbitSurface.projection J ⁻¹' frontier (ConvexDomain.imageDomain J (pieceDomain Δ F z))
    exact he ▸ hx
  · apply le_trans (measure_mono ?_) hA
    exact inter_subset_inter_left _ (image_mono subset_closure)

end WP.V5.CuspOpening
