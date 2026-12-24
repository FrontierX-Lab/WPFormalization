import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningAngularIdentification
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningFirstBranchLaw
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalOpeningLemma
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalOpeningInnerTiles
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPDictionary
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! The angular law and the physical degree-one opening on the actual WP sample. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

namespace WP.V5.CuspOpening

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology
open WP.V5.Brownian.BC
open WP.V5.Brownian.BC.Common
open WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.OpeningHead
open WP.External
open WP.External.HyperbolicPacking
open WP.V5.Local
open WP.V5.Local.WPSource
open WP.V5.Local.Joint
open WP.V5.Brownian
open WP.V5.Brownian.BC.CoefficientRoot
open WP.Geometry.HyperbolicModel
open WP.V5.Local.Representation
open WP.V5.Local.BorderedSource
open WP.V5.DenseGeometry
open WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift
open WP.V5.Local.CoreMarking
open WP.V5.Local.BasedCarrier
open OpeningHead
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.ReferenceCutModel
open WP.Geometry.HyperbolicModel.ConvexDomain
open SideDevelopment
open WP.V5.Brownian.BC.FiniteForestGeometry

set_option maxHeartbeats 2400000 in
-- The labelled WP dictionary unfolds through the normalized finite geometry.
/-- The labelled angle-volume law includes the original power of two. -/
theorem joint_opening_labelled_corners (N : ℕ) (hs : WP.Stable 0 (N + 2)) :
    ((G₀).wpMeasure 0 (N + 2) (fun _ => 0)).map
        (fun X => (openingCornerTree ((actualFiniteWPDictionary ((W₀).typeData 0 (N + 2)
          hs)).encode X).1, ((actualFiniteWPDictionary ((W₀).typeData 0 (N + 2) hs)).encode
            X).2)) =
      ((2 : ℝ≥0∞) ^ (N+2-3)) • (openingCornerCellSum N).prod Measure.count :=
  original_wp_bmz_bc_labelled_corner_law
    (actualFiniteWPDictionary ((W₀).typeData 0 (N + 2) hs))

set_option maxHeartbeats 2400000 in
-- The labelled WP dictionary unfolds through the normalized finite geometry.
/-- The joint density of the outgoing angles in the first triangle. -/
theorem joint_opening_first_vertex (N : ℕ) (hs : WP.Stable 0 (N + 2))
    (hN : 2 ≤ N) :
    (wpProbability (G₀) 0 (N + 2)).map
      (fun X => openingOutgoingHeadFromCorners (openingCornerTree ((actualFiniteWPDictionary
        ((W₀).typeData 0 (N + 2) hs)).encode X).1)) =
      (volume : Measure Pair).withDensity (sourceOpeningFirstDensity N) :=
  original_wp_opening_first_vertex_law
    (actualFiniteWPDictionary ((W₀).typeData 0 (N + 2) hs)) hN

set_option maxHeartbeats 2400000 in
-- The labelled WP dictionary unfolds through the normalized finite geometry.
/-- Keep both subtrees and the prescribed size of the first one. -/
theorem joint_opening_branch_size (N : ℕ) (hs : WP.Stable 0 (N + 2))
    (k : ℕ) (hN : 2 ≤ N) (hk : k ≤ N) (A : Set Pair) (B C : Set FiniteTree)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    ((wpProbability (G₀) 0 (N + 2)).map (fun X => openingFirstBranch ((actualFiniteWPDictionary
      ((W₀).typeData 0 (N + 2) hs)).encode X).1))
      (A ×ˢ ((B ∩ {t | t.1.numLeaves = k}) ×ˢ C)) =
      (treeCoefficient N 0)⁻¹ * ∫⁻ p in A ∩ openingHeadDomain,
        ((treeCoefficient k p.1) * (fixedSizeTreeMeasure p.1 k) B) *
          ((treeCoefficient (N-k) p.2) * (fixedSizeTreeMeasure p.2 (N-k)) C) :=
  original_wp_opening_first_branch_size_rectangle
    (actualFiniteWPDictionary ((W₀).typeData 0 (N + 2) hs)) k hN hk A B C hA hB hC

set_option maxHeartbeats 6800000 in
-- The labelled WP dictionary unfolds through the normalized finite geometry.
/-- The actual leaf gluing, unchanged chamber and global Sobolev cutoff on the same sample. -/
theorem joint_opening_gluing_and_energy :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (N : ℕ) (hs : WP.Stable 0 (N + 2)) (L : ℝ) (hL : 0 < L),
      let B := B₀
      let W := (W₀).typeData 0 (N + 2) hs
      let F := actualFiniteWPNormalizedGeometrySource
      let D := actualFiniteWPDictionary W
      ∀ᵐ X ∂wpProbability (G₀) 0 (N + 2),
        ∃ ht : StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
          let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
          let R := F.realize t
          let U := W.sourceCusps X
          let Δ := U.lift.group
          letI := U.discrete
          letI := U.free
          let ΓL := openingFoldSurfaceGroup R.geometry.atlas (openingStrength L)
            (openingStrength_pos hL).le
          let l := openingFoldCoherentLift R.geometry.atlas (openingStrength L)
            (openingStrength_pos hL).le
          letI := native_free_of_torsionFree _ ΓL.property.2
          letI := lift_discrete (Deck ΓL) l
          letI := lift_free (Deck ΓL) l
          (∃ Q : SL(2,ℝ),
            (Deck (B.group 0 (N + 2) hs X)).map (MulAut.conj (QuotientGroup.mk Q :
              PSL2)).toMonoidHom =
              holonomyGroup R.geometry.atlas ∧
            (QuotientGroup.mk Q : PSL2) * (U.peripheral.generator 0 : PSL2) *
                (QuotientGroup.mk Q : PSL2)⁻¹ = (QuotientGroup.mk (openingMatrix 0) : PSL2)) ∧
          (∀ i : OpeningFoldIndex t.val,
            bmzDegreeOneDevelopedLeafPairing R.geometry.atlas.chart hL i =
              openingFoldGenerator R.geometry.atlas (openingStrength L) i) ∧
          (∀ (v w : Vertex (.inl t.val)) (i j : Fin 3) (r : ℝ),
            AdjacentSides (.inl t.val) v i w j →
            R.geometry.atlas.chart v • sidePoint i r =
              R.geometry.atlas.chart w • sidePoint j
                (vertexCentre (.inl t.val) v i + vertexCentre (.inl t.val) w j - r)) ∧
          openingPhysicalChamber R.geometry.atlas 0 =
            openingPhysicalChamber R.geometry.atlas (openingStrength L) ∩ {z | 0 ≤ z.re} ∧
          (openingPhysicalChamber R.geometry.atlas (openingStrength L) ∩
            CoreCover.coreDomain (Deck ΓL)) ∩ {z | 0 ≤ z.re} =
              openingPhysicalChamber R.geometry.atlas 0 ∩ openingTargetHalfDisk (openingStrength
                L) ∧
          ∀ Q : SL(2,ℝ),
            (Deck (B.group 0 (N + 2) hs X)).map (MulAut.conj (QuotientGroup.mk Q :
              PSL2)).toMonoidHom =
              holonomyGroup R.geometry.atlas →
            ∀ (φ : OrbitSurface Δ → ℝ) (M : NNReal) (Y : ℝ),
              1 < Y → L*Y ≤ ε → LipschitzWith M φ →
              (∀ q, φ q ∈ Icc (0:ℝ) 1) →
              (∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ),
                φ (OrbitSurface.projection Δ (Q⁻¹ • openingRailPoint x y hy)) = 1) →
              HasLiftedOpeningH1Cutoff ΓL l
                (OrbitSurface.area Δ (Function.support φ))
                (weakEnergy Δ (fun q => (φ q:ℂ))+ENNReal.ofReal (C*(M:ℝ)^2*L^2*Y)) := by
  obtain ⟨ε,C,hε,hC,hOpen⟩ :=
    original_actual_finite_degree_one_opening_h1_cutoff_nonincreasing_area
  refine ⟨ε,C,hε,hC,?_⟩
  intro N hs L hL B W F D
  filter_upwards [old_wp_opening_leaf_period_one_ae D] with X hNorm
  obtain ⟨ht,a,hGroup,hRoot⟩ := hNorm
  obtain ⟨Q₀,rfl⟩ := QuotientGroup.mk_surjective a
  let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
  let R := F.realize t
  refine ⟨ht,⟨Q₀,hGroup,hRoot⟩,?_,R.geometry.atlas.edge_match,
    original_chamber_eq_nonnegative_part_of_opening R.geometry.atlas (openingStrength_pos hL).le,
    actual_positive_core_unchanged_side_eq_retained_old_chamber t R (openingStrength_pos hL),?_⟩
  · intro i
    unfold bmzDegreeOneDevelopedLeafPairing openingFoldGenerator
    by_cases hi : i.val = rootVertex _
    · have hp := bmz_rib_generator_opening_physical_length hL
      dsimp only at hp
      simp only [hi, ite_true]
      have hc : (F.realize (⟨(D.encode X).1, ht⟩ : StrictFiniteTree 0)).geometry.atlas.chart
          (rootVertex (.inl (D.encode X).1)) = 1 := R.geometry.atlas.root_chart
      rw [hc, one_mul, inv_one, mul_one]
      exact congrArg QuotientGroup.mk hp
    · simp only [ite_eq_right hi,foldGenerator]
  let U := W.sourceCusps X
  let Δ := U.lift.group
  let Γ := R.cusps.lift.group
  let : DiscreteTopology Δ := U.discrete
  let : IsCancelSMul Δ ℍ := U.free
  let : DiscreteTopology Γ := R.cusps.discrete
  let : IsCancelSMul Γ ℍ := R.cusps.free
  intro Q hQ φ M Y hY hSmall hφ hRange hStrip
  let Λ := actualGroup R.geometry.atlas R.geometry.holonomy
  let e := completeLiftedConjugacy (B.group 0 (N + 2) hs X) Λ U.lift R.cusps.lift
    (QuotientGroup.mk Q) hQ
  let ψ : OrbitSurface Γ → ℝ := φ ∘ e.symm
  have hProj (z : ℍ) : e (OrbitSurface.projection Δ z) = OrbitSurface.projection Γ (Q • z) :=
    completeLiftedConjugacy_projection _ _ _ _ _ hQ z
  have hIso := completeLiftedConjugacy_isometry (B.group 0 (N + 2) hs X) Λ U.lift R.cusps.lift
    (QuotientGroup.mk Q) hQ
  have hMP := completeLiftedConjugacy_measurePreserving (B.group 0 (N + 2) hs X) Λ U.lift
    R.cusps.lift
    (QuotientGroup.mk Q) hQ
  obtain ⟨hLip,_,hEnergy,hArea⟩ :=
    conjugate_original_lipschitz_cutoff Δ Γ e Q hProj hIso hMP φ hφ
  have hValues (z : OrbitSurface Γ) : ψ z ∈ Icc (0:ℝ) 1 := hRange (e.symm z)
  have hOne (y : ℝ) (hy : Y ≤ y) (hy₀ : 0 < y) (x : ℝ) :
      ψ (OrbitSurface.projection Γ (openingRailPoint x y hy₀)) = 1 := by
    have hPoint := hProj (Q⁻¹ • openingRailPoint x y hy₀)
    rw [smul_inv_smul] at hPoint
    rw [←hPoint]
    exact (congrArg φ (e.symm_apply_apply _)).trans (hStrip y hy hy₀ x)
  have hTrial := hOpen t R hL hY hSmall ψ M hLip hValues hOne
  change weakEnergy Γ (fun z => (ψ z:ℂ)) = _ at hEnergy
  change OrbitSurface.area Γ (Function.support ψ) = _ at hArea
  rw [hEnergy,hArea] at hTrial
  exact hTrial

end WP.V5.CuspOpening
