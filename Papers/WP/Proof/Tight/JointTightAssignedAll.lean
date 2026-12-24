import Papers.WP.Proof.Tight.JointTightCrossing
import Papers.WP.Proof.Tight.JointTightMarkedMinima
import Papers.WP.Proof.Local.TightPartialRead

/-! The actual partially filled surface supplies the common quotient for
the minimal representative argument and the transverse return argument. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssignedAll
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
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open TightAssigned TightAssignedMass TightAssignedParent TightAssignedReflect TightWords
open CuspCarry
open TightAssignedMatch TightAssignedLive TightAssignedApart TightFill

variable {p n k g : ℕ} {R : CofiniteSurfaceGroup}
    {P : PeripheralSystem R.val (p + n)}
    (D : MulticurveCutData p k) (a : Fin n → Fin D.components)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))

section Parent
variable (u : Fin k → PSLAxis R.val)
    {S : Fin D.components → CofiniteSurfaceGroup}
    (Q : ∀ c, PeripheralSystem (S c).val ((TightAssigned.extend D a).boundaryCount c))
    (T : ∀ c, ReferencePants (S c) (Q c) (D.genus c))
    (j : ∀ c, Deck (S c).val →* Deck R.val)
    (hSide : ∀ c, CuspTag.Side P u (TightAssigned.extend D a) c (Q c) (j c))
    (hReady : Ready u (TightAssigned.extend D a) S Q j)

include hs T hSide hReady in
theorem nonperipheral_power (i : Fin k) (r : Fin (p + n)) (m : ℤ) :
    word P p (u i).deck ≠ word P p ((P.generator r) ^ m) := by
  intro h
  let Z := fun b : Fin (p + n) => p ≤ b.val ∨ b = r
  have hZ (b d : Fin p) (hb : Z (b.castAdd n)) (hd : Z (d.castAdd n)) : b = d := by
    have hb' := hb.resolve_left b.isLt.not_ge
    have hd' := hd.resolve_left d.isLt.not_ge
    exact Fin.ext (congrArg (fun v : Fin (p + n) => v.val) (hb'.trans hd'.symm))
  obtain ⟨F,hF,hG⟩ := tint D a hs u Q T j hSide hReady.2 Z (fun _ => Or.inl) hZ
  apply hG i
  apply (kernel_iff P _ _ h F (fun r hr => (hF r).mpr (Or.inl hr))).mpr
  rw [map_zpow, (hF r).mpr (Or.inr rfl), one_zpow]

end Parent

section Native
local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable (hst : Stable g p) (hg : Stable g (p + n))
    (L : Fin p → ℝ) (K : Fin n → ℝ)

local notation "S₀" => (W₀).typeData g (p + n) hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "D₀" => TightAssigned.extend D a
local notation "st₀" => fun c => TightAssigned.stable D a c hs
local notation "K₀" c:max => (W₀).typeData _ _ (TightAssigned.stable D a c hs)
local notation "Q₀" c:max => (K₀ c).referencePeripheral
local notation "L₀" => actualWPPeripheral g p hst

set_option maxHeartbeats 2600000 in
-- Compare the two marked group actions in the actual dependent family of child surfaces.
include hst in
theorem actual : Geometric hg D a hs L K := by
  intro E l ι _hCh hSide hReady x ρ hρ τ hτ ht
  let T (c : Fin D.components) : ReferencePants (K₀ c).reference (Q₀ c) (D.genus c) :=
    actualWPPants _ _ ((st₀) c)
  let E' := actualWPPants g p hst
  obtain ⟨M,hM,hB,hR⟩ := TightFill.exists_partial_reads (P₀) (L₀) E E'
  have hf (b d : Deck (R₀).val) : word (P₀) p b = word (P₀) p d ↔
      pslConjugateOrInverse (M.deck b) (M.deck d) :=
    (CuspDefect.projection_eq_capped (P₀) (referenceUnorientedWord b)
      (referenceUnorientedWord d)).trans (hR b d)
  refine ⟨?_, TightCrossing.no_crossing D a hs E l (fun c => Q₀ c) T ι hSide hReady
    hst x ρ hρ τ hτ ht M.deck hf⟩
  exact TightMarkedCaps.simple_minima ρ M hB hf E' hM (E.axis ∘ l) (CuspAdapted.simple E l).1
    (TightAssignedLive.alive D a hs (E.axis ∘ l) (fun c => Q₀ c) T ι hSide hReady.2)
    (fun i b m => nonperipheral_power D a hs (E.axis ∘ l) (fun c => Q₀ c) T ι hSide hReady
      i (b.castAdd n) m)

end Native

open TightTopology TightGeometry

theorem geometric : GeometricMatching := by
  intro g p n k o hst _hk hg L K _hL _hK a
  exact actual (topology.cut o) a (topology.cut_stable o) hst hg L K

theorem matching : TightIntegration.Matching :=
  TightAssignedMatch.matching geometric

local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

def integration :
    BuddLionsTightIntegration jointGeometry jointTightRegions (H₀) geodesics topology :=
  TightIntegration.integration matching

end WP.V5.GenuineChildCut.TightAssignedAll
end
