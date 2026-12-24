import Papers.WP.Proof.Local.TightParitySystem
import Papers.WP.Proof.Tight.JointTightDescriptor
import Papers.WP.Proof.Tight.JointCuspMerge

/-! Dual periods survive the change from the native chart to a given ordered cut. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightParity
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

open WP.Critical WP.Critical.CutGraphData TightChildPieces
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable {g p n k : ℕ}
open TightDescriptor

lemma pullback {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {M : GeometricMarkingGroup P} (u v : Fin k → PSLAxis R.val)
    (hh : Dual P v) (ho : (fun i => referenceWordClass (v i).deck) ∈
      MulAction.orbit (MappingClass P M) (fun i => referenceWordClass (u i).deck)) :
    Dual P u := by
  obtain ⟨z, hz⟩ := ho
  let _ := M.inner_normal
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective z
  have hm : mappingClassOf P M f = z := hf
  have ha := (M.geometric_mem f.val).mp f.property
  intro i
  obtain ⟨F, hp, hv⟩ := hh i
  refine ⟨F.comp f.val.toMonoidHom, fun b => ?_, fun j => ?_⟩
  · obtain ⟨d, hd⟩ := ha.1 b
    exact same F ⟨d, Or.inl hd⟩ inv_one (hp b)
  have hw : referenceWordClass (f.val (u j).deck) = referenceWordClass (v j).deck := by
    rw [← markingClassOf_referenceWordClass M f (u j).deck, hm]
    exact congrFun hz j
  exact same F ((referenceWordClass_eq_iff _ _).mp hw.symm) (tag_inv i j) (hv j)

variable (hg : Stable g (p + n))
local notation "S₀" => (W₀).typeData g (p + n) hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "l₀" => classicalLift (Deck (R₀).val) (R₀).val.property.2
local notation "A₀" => fun _ : Fin (p + n) => (0 : ℝ)

set_option maxHeartbeats 3600000 in
-- A native chart gives actual chamber inclusions and the same indexed cut.
set_option maxRecDepth 7000 in
-- Transport the characters through the orbit equivalence.
theorem dual (u : Fin k → PSLAxis (R₀).val) (hu : IsSimpleCut (R₀).val u)
    (hq : (diagram hg u hu).components ≤ 1) : Dual (P₀) u := by
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  let D := diagram hg u hu
  obtain ⟨st, hc, he⟩ := topological hg u hu
  obtain ⟨S, _⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  let b : LengthFace (p + n) {r | (A₀) r = 0} :=
    ⟨(A₀), fun _ => ⟨fun h => h, fun h => (h rfl).elim⟩⟩
  intro i
  obtain ⟨E,C,j,F,J,φ,hCh,hφ,hPeriod,hKernel,hCut,_⟩ :=
    CuspChamber.chart W₀ S D st hg i hc he (l₀) b
  have hi : Nonempty ((CuspAdapted.diagram (l₀) (P₀) (E.axis ∘ j)
      (CuspAdapted.simple E j)).Isomorphism D) := by
    rw [CuspAdapted.diagram_eq]
    exact hCut
  obtain ⟨I⟩ := hi
  have hor := (marked_ordered_descriptor_iff_orbit W₀ (S₀) (l₀) (E.axis ∘ j)
    (CuspAdapted.simple E j) D I (fun i => referenceWordClass (u i).deck)).mp
    ⟨u, hu, fun _ => rfl, ⟨MulticurveCutData.Isomorphism.refl D⟩⟩
  let G₀ := actualReferencePantsCut (R₀) (l₀) (P₀) E
  have h := recover W₀ (R₀) (l₀) (P₀) G₀.classes G₀.injective G₀.simple G₀.disjoint
    (actual_reference_native_finite_area (R₀) (l₀)) j D st J hCh hq
  exact pullback u (E.axis ∘ j) (aligned _ _ (E.axis ∘ j) (fun i =>
    original_adapted_physical_word_eq_native (R₀) (P₀) (l₀) E (j i)) h)
    (MulAction.mem_orbit_symm.mp hor) i

end WP.V5.GenuineChildCut.TightParity
end
