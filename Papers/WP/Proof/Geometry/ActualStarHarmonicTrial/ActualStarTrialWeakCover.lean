import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialLocalWeak

/-! The actual ambient upper half-plane is covered by original-component
constant patches and REAL deck translates of harmonic collar patches. Metric
quotient distance supplies a near-axis lift, not a chosen coverage field. -/

noncomputable section
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
open ConvexDomain WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicCompactCore
open Axial Axial.Classification Axial.CyclicCoordinates

theorem actual_planeLift_deck_invariant (Gamma : Subgroup SL(2, ℝ))
    (u : OrbitSurface Gamma → ℂ) (gamma : Gamma) :
    EqOn (planeLift Gamma u ∘ moebiusPlane (gamma : SL(2, ℝ))) (planeLift Gamma u) upperPlane := by
  intro p hp
  let z : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
  change planeLift Gamma u (moebiusPlane (gamma : SL(2, ℝ)) (z.re, z.im)) =
    planeLift Gamma u (z.re, z.im)
  rw [moebiusPlane_actual, actual_planeLift_projection, actual_planeLift_projection]
  exact congrArg u (OrbitSurface.projection_smul Gamma gamma z)

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))

def actualStarTrialOpenPatch (R : F → ℝ) :
    Components Gamma F ⊕ (F × Gamma) → Set Plane
  | .inl v => actualQuotientOpenLift Gamma
      (componentImage Gamma F v ∩ actualStarTrialExterior Gamma F R)
  | .inr (c, gamma) => framedOpenSet (gamma : SL(2, ℝ)) (actualStarTrialCollarPatch Gamma F R c)

theorem actualStarTrialOpenPatch_open (R : F → ℝ)
    (i : Components Gamma F ⊕ (F × Gamma)) : IsOpen (actualStarTrialOpenPatch Gamma F R i) := by
  cases i with
  | inl v => exact planeInterior_isOpen _
  | inr p =>
    exact isOpen_framedOpenSet _ (isOpen_framedOpenSet _ (isOpen_physicalFermiStrip _ _ _))

theorem actualStarTrialOpenPatch_cover (R : F → ℝ) (hR : ∀ c, 0 < R c) :
    upperPlane ⊆ ⋃ i, actualStarTrialOpenPatch Gamma F R i := by
  classical
  intro p hp
  let z : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
  by_cases hx : OrbitSurface.projection Gamma z ∈ actualStarTrialExterior Gamma F R
  · have hcomp := actualStarTrialExterior_subset_complement Gamma F R hR hx
    let v : Components Gamma F := ConnectedComponents.mk ⟨OrbitSurface.projection Gamma z, hcomp⟩
    have hv : OrbitSurface.projection Gamma z ∈ componentImage Gamma F v :=
      (componentImage_iff Gamma F v ⟨_, hcomp⟩).mpr rfl
    apply mem_iUnion_of_mem (.inl v)
    refine ⟨hp, ?_⟩
    have ho := ((componentImage_open Gamma F v).inter
      (actualStarTrialExterior_open Gamma F R)).preimage (OrbitSurface.continuous_projection Gamma)
    rw [ho.interior_eq]
    exact ⟨hv, hx⟩
  · obtain ⟨c, hc⟩ := not_forall.mp hx
    have hdist : infDist (OrbitSurface.projection Gamma z) (Classes.trace Gamma c.val) < R c + 1 :=
      (le_of_not_gt hc).trans_lt (by linarith)
    have ht := representedAxis_projected_trace_eq Gamma (Classes.representative Gamma c.val)
      (classDeck Gamma c.val) (classDeck_hyperbolic Gamma c.val)
      ((deckEquiv Gamma).apply_symm_apply _).symm
    have himage : OrbitSurface.projection Gamma z ∈ OrbitSurface.projection Gamma ''
        {w | infDist w (range (hyperbolicAxis (classDeck Gamma c.val)
          (classDeck_hyperbolic Gamma c.val))) < R c + 1} := by
      rw [projection_image_metric_tube Gamma _ (range_nonempty _)]
      change infDist _ (OrbitSurface.projection Gamma '' range _) < _
      rw [← ht]
      exact hdist
    obtain ⟨w, hw, hwp⟩ := himage
    change infDist w _ < _ at hw
    rw [actual_upstairs_distance_Fermi] at hw
    have hw0 : (w.re, w.im) ∈ actualStarTrialCollarPatch Gamma F R c := by
      refine ⟨w.im_pos, ?_, ?_⟩
      · rw [moebiusPlane_actual]
        exact ((classAxisFrame Gamma c.val)⁻¹ • w).im_pos
      · have hcoord := (abs_lt.mp hw)
        have hh : axialFermiChart (classDeck Gamma c.val) (classDeck_hyperbolic Gamma c.val) w ∈
            openCylinder (-R c - 1) (R c + 1) := ⟨by linarith [hcoord.1], hcoord.2⟩
        change physicalFermiInverse (Classes.length Gamma c.val)
          (moebiusPlane (classAxisFrame Gamma c.val)⁻¹ (w.re, w.im)) ∈
            openCylinder (-R c - 1) (R c + 1)
        have hframe : classAxisFrame Gamma c.val =
            conjugator (classDeck Gamma c.val) (classDeck_hyperbolic Gamma c.val) := rfl
        simpa only [axialFermiChart_plane, original_class_deck_length, hframe] using hh
    obtain ⟨gamma, hgamma⟩ := (OrbitSurface.projection_eq_iff Gamma w z).mp hwp
    apply mem_iUnion_of_mem (.inr (c, gamma))
    refine ⟨hp, ?_⟩
    change moebiusPlane (gamma : SL(2, ℝ))⁻¹ p ∈ actualStarTrialCollarPatch Gamma F R c
    have hzcoords : (z.re, z.im) = p := rfl
    rw [← hzcoords, moebiusPlane_actual, ← hgamma]
    simpa only [Subgroup.smul_def, inv_smul_smul] using hw0

end WP.V5.Stage1.FermiCollar
