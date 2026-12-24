import Papers.WP.Proof.Local.GenuineCutModuli.OriginalDescriptorLabels
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus
import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! Compact standard pairs at the vertices of the literal marked cut and
at its fixed original all-cusp reference. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open WP.Geometry.HyperbolicCusps PrimitiveAxisBridge ConvexDomain GlobalFactory PhysicalCuspLabels
open WP.Geometry.HyperbolicGaussBonnet WP.Topology.StandardOrientable WP.External

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "a" c:max => (componentEquiv Δ κ hi hs hd hf β).symm c
local notation "z" c:max => GlobalFactory.lift Δ F (a c)
local notation "hz" c:max => lift_mem Δ F (a c)
local notation "C" c:max => pieceDomain Δ F (z c)
local notation "Γ" c:max => pieceGroup Δ F (z c)

/-- The topology and number of labelled ends of a genuine vertex agree
with its own original marked descriptor. -/
theorem native_marked_standard_pair (c : Fin (D).components) :
    Nonempty (PairModel (finiteCutCompactCore Δ F (z c) (hz c))
      (markedCoreBoundary Δ F hS hD (z c) (hz c) hf) ((D).genus c) ((D).boundaryCount c)) := by
  obtain ⟨B,m,U,hB,_,hm,_⟩ := OriginalBD.borderedGeometry_genus_semantics Δ F (z c) (hz c) hf hS hD
  let := finite_cut_boundary_components Δ F hS hD (z c) (hz c)
  let := finite_finiteCutCuspClasses Δ F (z c) (hz c) hf
  have hCards : Nat.card (markedIndex Δ F (z c)) =
      Nat.card (ConnectedComponents (boundary (Γ c) (C c))) + Nat.card (ParabolicCuspClass (Γ c)) :=
    Nat.card_sum
  have hm' : m = (D).boundaryCount c := hm.trans (hCards.symm.trans
    ((Nat.card_congr (nativeMarkedBoundaryDescriptorEquiv Δ κ hi hs hd hf β c)).trans
      (Nat.card_eq_fintype_card)))
  have hg : (OriginalBD.borderedGeometry Δ F (z c) (hz c) hf hS hD).genus = (D).genus c := rfl
  subst B
  simpa only [hm',hg] using (Nonempty.intro U)

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

namespace WP.V5.Local.WPSource.ClassicalWPTypeSource

open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.CompleteFiniteType WP.Topology.StandardOrientable
open WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local WP.V5.Local.MarkedReference WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.External
open WP.V5.Local.ConformalWitness.CuspDiskFamily

/-- The actual complete reference pants give a compact standard pair
at a sufficiently deep horocycle independently of its WP measure. -/
theorem _root_.WP.V5.Local.MarkedReference.native_reference_standard_pair_of_pants
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    (Q : ReferencePants R P g) :
    let Γ := classicalLift (Deck R.val) R.val.property.2
    let := classicalLift_discrete (Deck R.val) R.val.property.2
    let := classicalLift_free (Deck R.val) R.val.property.2
    ∃ d : ℝ, 0 < d ∧ d < fillCut ∧ Nonempty (PairModel
      (deepParabolicTruncation Γ.group d) (coreBoundary Γ.group d) g n) := by
  let Γ := classicalLift (Deck R.val) R.val.property.2
  let := classicalLift_discrete (Deck R.val) R.val.property.2
  let := classicalLift_free (Deck R.val) R.val.property.2
  let hΓ := actual_reference_native_finite_area R Γ
  let A := corePairData Γ.group hΓ
  have hg : A.genus = g := actual_reference_geometricGenus R Γ hΓ P Q
  have hn : cuspNumber Γ.group = n := actual_cuspClass_card R.val Γ P
  have hP : Nonempty (PairModel (deepParabolicTruncation Γ.group A.depth)
      (coreBoundary Γ.group A.depth) A.genus (cuspNumber Γ.group)) := ⟨A.pair⟩
  exact ⟨A.depth,A.positive,A.small,by simpa only [hg,hn] using hP⟩

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {h : WP.Stable g n}
  (S : ClassicalWPTypeSource B g n h)

/-- The original all-cusp WP type supplies the common reference compact
pair at an actual sufficiently deep horocycle truncation. -/
theorem native_reference_standard_pair :
    let Γ := classicalLift (Deck S.reference.val) S.reference.val.property.2
    let := classicalLift_discrete (Deck S.reference.val) S.reference.val.property.2
    let := classicalLift_free (Deck S.reference.val) S.reference.val.property.2
    ∃ d : ℝ, 0 < d ∧ d < fillCut ∧ Nonempty (PairModel
      (deepParabolicTruncation Γ.group d) (coreBoundary Γ.group d) g n) :=
  native_reference_standard_pair_of_pants S.pants

end WP.V5.Local.WPSource.ClassicalWPTypeSource
