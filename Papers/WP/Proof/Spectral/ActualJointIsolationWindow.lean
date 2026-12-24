import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeExteriorArc
import Papers.WP.Proof.Spectral.FixedEnergy.PantsCollisionSharpCut
import Papers.WP.Proof.Spectral.FixedEnergy.PantsCollisionSharpCoarsening
import Papers.WP.Proof.Spectral.FixedEnergy.PantsIsolationSharpWindow
import Papers.WP.Proof.External.BorderedGeodesicClassics
import Papers.WP.Proof.Spectral.Huang.RecordSource.CanonicalTypedCarrierIntegrals
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCuts

/-! Physical collision witnesses and one compatible family of window deletion budgets. -/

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

namespace WP.V5.Stage1.FixedEnergy

open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Critical
open WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.LeafGenerators
open WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.ExteriorArc WP.V5.Stage1.LeafNeighborhood
open WP.V5.Critical.DisjointPants WP.V5.EndpointCuts WP.V5.Stage1.SourceBranchArea
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CarrierCount
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Asymptotics _root_.Topology

section Collisions

variable {g n k : ℕ} (o : (T₀).Orbit g n k) (X : (G₀).Moduli g n (fun _ => 0))
  (κ : Fin k → (H₀).Primitive g n X) (hκ : (T₀).orbitMem o X κ)
  (l : SL2Lift (sourceDeck ((A₀).model g n X).surface))

local notation "B" => (A₀).model g n X
local notation "hc" => (AC₀).complete_domain g n X
local instance collisionDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance collisionFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (B)) hc
  (BorderedGeometry.curves (B)) l (physicalCut A₀ X κ)
local notation "Q" => CutComponentRealization.piece ((K₀).cut o X κ hκ)

theorem joint_collision_exterior_arc
    (leaf : Fin k → Fin ((T₀).cut o).components) (hleaf : ∀ i, PantsLeafData ((T₀).cut o) i
      (leaf i))
    (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (z i) = (Q (leaf i)).point '' intrinsicInterior (Q (leaf
      i)).model)
    (R : ℝ)
    (hFail : ¬Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin k => F) z
      (fun _ => R))) :
    ∃ C D : selectedComponents l.group F z, C ≠ D ∧
      ∃ (i j : Fin k) (γ η : l.group) (a : ℝ → ℍ) (ℓ : ℝ),
        C.val.val = (fun x : ℍ => γ • x) '' cutComponent l.group F (z i) ∧
        D.val.val = (fun x : ℍ => η • x) '' cutComponent l.group F (z j) ∧
        (i = j → ((γ⁻¹ * η : l.group) : SL(2,ℝ)) ∉ pieceGroup l.group F (z i)) ∧
        0 < ℓ ∧ ℓ < 2*R ∧ Isometry a ∧
        a 0 ∈ frontier (componentClosure l.group F C.val) ∧
        a ℓ ∈ frontier (componentClosure l.group F D.val) ∧
        ((B).surface.project (a 0)) ∈ (B).curves.trace ((A₀).primitiveEquiv g n X (κ i)) ∧
        ((B).surface.project (a ℓ)) ∈ (B).curves.trace ((A₀).primitiveEquiv g n X (κ j)) ∧
        InjOn ((B).surface.project ∘ a) (Icc 0 ℓ) ∧
        eVariationOn ((B).surface.project ∘ a) (Icc 0 ℓ) = ENNReal.ofReal ℓ ∧
        (∀ t ∈ Ioo 0 ℓ, ∀ e, (B).surface.project (a t) ∉ range (Q (leaf e)).point) ∧
        ∀ E H : selectedComponents l.group F z, E ≠ H →
          ∀ x ∈ componentClosure l.group F E.val, ∀ y ∈ componentClosure l.group F H.val,
            ℓ ≤ dist x y :=
  moving_edge_first_exterior_arc_of_failure A₀ T₀ AC₀ K₀ o X κ hκ l leaf hleaf z hz hY R hFail

theorem joint_collision_planar_cut
    (hg : 2 ≤ g)
    (leaf : Fin k → Fin ((T₀).cut o).components) (hleaf : ∀ i, PantsLeafData ((T₀).cut o) i
      (leaf i))
    (p : Fin k → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
    (hY : ∀ i, sourceImage B hc l F (p i) = (Q (leaf i)).point '' intrinsicInterior (Q (leaf
      i)).model)
    (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) (hLen : ∀ i, (H₀).length (κ i) ≤ S)
    (hFail : ¬ Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin k => F) p
      (fun _ => R))) :
    ∃ (r : ℕ) (q : (T₀).Orbit g n r) (γ : Fin r → (H₀).Primitive g n X)
      (hγ : (T₀).orbitMem q X γ) (c : Fin ((T₀).cut q).components),
      1 ≤ r ∧ r ≤ 2 ∧
      (∑ e, (H₀).length (γ e)) ≤ 4 * S + 8 * R + 1 ∧
      (∀ e, ∃ b : Fin 2, ((T₀).cut q).edgeVertex (e,b) = c) ∧ ((T₀).cut q).genus c = 0 ∧
      (((((T₀).cut q).cuspSet {c}).card = 2 ∧ CutGraphData.degree ((T₀).cut q) c = 2) ∨
       ((((T₀).cut q).cuspSet {c}).card = 3 ∧ CutGraphData.degree ((T₀).cut q) c = 1) ∨
       ((((T₀).cut q).cuspSet {c}).card = 4 ∧ CutGraphData.degree ((T₀).cut q) c = 1)) ∧
      (4 ≤ g → ∃ i : Fin k, let region := pruningPieceInterior ((K₀).cut q X γ hγ) c
        pruningPieceInterior ((K₀).cut o X κ hκ) (leaf i) ⊆ region ∧
        (B).curves.trace ((A₀).primitiveEquiv g n X (κ i)) ⊆ region) :=
  original_pants_first_collision_sharp_cut A₀ T₀ AC₀ K₀ o X κ hκ l R₀ hg
    leaf hleaf p hp hY S R hS hR hLen hFail

end Collisions

noncomputable def jointWindowLabels (g n : ℕ) (Y : (G₀).Moduli g n (fun _ => 0)) :
    Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W₀ g n Y).group :=
  (WP.V5.SourceCuspLabels.exists_ambient_source_cusp_labels A₀ (AC₀).complete_domain
    W₀ g n (ambientModelStable A₀ (AC₀).complete_domain Y)).choose Y

theorem joint_window_labels_agree (g n : ℕ) (hs : WP.Stable g n) :
    sourceLabelsAgreeWithLift A₀ (AC₀).complete_domain (chosenAmbientWPLift W₀ g n)
      (jointWindowLabels g n) W₀ hs := by
  intro Y j
  exact (WP.V5.SourceCuspLabels.exists_ambient_source_cusp_labels A₀ (AC₀).complete_domain
    W₀ g n hs).choose_spec Y j

section Selection

variable {g n : ℕ} (X : (G₀).Moduli g n (fun _ => 0))
  (l : SL2Lift (sourceDeck ((A₀).model g n X).surface))

local notation "B" => (A₀).model g n X
local notation "hc" => (AC₀).complete_domain g n X
local instance windowDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance windowFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l

theorem joint_window_isolation
    (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R)
    (hg : 4 ≤ g) (hgS : Nat.ceil (2 * S / Real.pi) + 3 ≤ g)
    (candidates : Finset ((H₀).Primitive g n X)) (hCandidates : candidates ⊆ (H₀).shortPlanar X
      2 S) :
    ∃ (k : ℕ) (κ : Fin k → (H₀).Primitive g n X) (o : (T₀).Orbit g n k)
        (hκ : (T₀).orbitMem o X κ) (leaf : Fin k → Fin ((T₀).cut o).components) (p : Fin k → ℍ),
        let F := cutClasses (B).surface hc (B).curves l (physicalCut (A₀) X κ)
        let Q := CutComponentRealization.piece ((K₀).cut o X κ hκ)
        (∀ i, PantsLeafData ((T₀).cut o) i (leaf i)) ∧
        (∀ i, p i ∈ cutOpen l.group F) ∧
        (∀ i, sourceImage B hc l F (p i) =
          (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model) ∧
        ∃ (j : ℕ) (sel : Fin j ↪ Fin k),
          (∀ i, κ (sel i) ∈ candidates) ∧
          Function.Injective
            (jointNeighborhoodProjection l.group (fun _ : Fin j => F) (p ∘ sel) (fun _ => R)) ∧
          (candidates.card : ℝ≥0∞) ≤ (j : ℝ≥0∞) +
            fixedWindowPantsDeletionMajorantAtLift (A₀) (T₀) (AC₀) X S R
              (chosenAmbientWPLift W₀ g n X) (jointWindowLabels g n X) := by
  obtain ⟨hLift, h⟩ := original_fixed_window_pants_isolation A₀ T₀ AC₀ K₀ X l R₀
    WP.Geometry.Classical.bordered_geodesic_classics S R hS hR hg hgS candidates hCandidates
  exact h (jointWindowLabels g n)

end Selection

theorem joint_window_deletion_measurable {g n : ℕ}
    (hg : 4 ≤ g) (hs : WP.Stable g n) (S R : ℝ) :
    Measurable (fun Y => fixedWindowPantsDeletionMajorantAtLift A₀ T₀ AC₀ Y S R
      (chosenAmbientWPLift W₀ g n Y) (jointWindowLabels g n Y)) :=
  fixed_window_pants_deletion_majorant_measurable A₀ T₀ AC₀ W₀ J₀ hg hs S R
    (jointWindowLabels g n) (joint_window_labels_agree g n hs)

theorem joint_window_deletion_cost
    {ι : Type*} {ℓ : Filter ι} (gs ns : ι → ℕ)
    (hg : Tendsto gs ℓ atTop) (hn : Tendsto ns ℓ atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) ℓ (𝓝 0))
    (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    let L (i : ι) := chosenAmbientWPLift W₀ (gs i) (ns i)
    let cost (i : ι) := ∫⁻ Y, fixedWindowPantsDeletionMajorantAtLift (A₀) (T₀) (AC₀) Y S R
        (L i Y) (jointWindowLabels (gs i) (ns i) Y) ∂wpProbability (G₀) (gs i) (ns i)
    (∀ᶠ i in ℓ, cost i ≠ ⊤) ∧
    (fun i => (cost i).toReal) =o[ℓ] (fun i => (ns i : ℝ) ^ 2 / (gs i : ℝ)) :=
  sublinear_fixed_window_pants_deletion_majorant_isLittleO A₀ T₀ AC₀ W₀ J₀ gs ns hg hn hd S R hS
    hR
    (fun i => jointWindowLabels (gs i) (ns i)) (fun i => joint_window_labels_agree (gs i) (ns i))

end WP.V5.Stage1.FixedEnergy
