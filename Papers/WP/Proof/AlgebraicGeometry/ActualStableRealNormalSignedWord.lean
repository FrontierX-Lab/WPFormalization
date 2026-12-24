import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalWallAxis
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPairAction

/-! Trace readout for the specific deck pair of a marked gap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut


open BasedPair
open WP.Geometry.HyperbolicModel.Axial.Classification

include hL in
theorem signed_word (o : ℍ) (ho : o ∈ interior C) (j : BoundaryWall C)
    {A : SL(2, ℝ)} (ha : aligned A)
    {g : l.group} (hg : same (matrix o ho j g) A) :
    physicalLength (ρ.val.hom ((δ).symm g)) = traceLength A := by
  let d := (δ).symm g
  have hd : δ d = g := (δ).apply_symm_apply _
  have hd' : d ≠ 1 := by
    intro e
    rw [e, map_one] at hd
    have hm : matrix o ho j g = 1 := by rw [← hd, matrix, Subgroup.coe_one, mul_one, inv_mul_cancel]
    have h := ha.2.2.1
    rw [hm] at hg
    rcases hg with h'|h'
    · rw [← h'] at h
      norm_num at h
    have he : A = -1 := by rw [h', neg_neg]
    rw [he] at h
    norm_num at h
  have he : (QuotientGroup.mk g.val : PSL2) = ρ.val.hom d := by
    rw [← hd, l.projects]
    let b : Deck Γ := ρ.val.hom.rangeRestrict d
    exact congrArg Subtype.val (l.equivalence.apply_symm_apply b)
  have ht := trace_conjugate (g : SL(2, ℝ)) (wallFrame C o ho j)⁻¹
  rw [inv_inv] at ht
  have hu : traceLength A = traceLength g.val := by
    have ht' : traceLength (matrix o ho j g) = traceLength g.val := by
      rw [traceLength, traceLength, matrix, ht]
    rcases hg with h|h
    · rwa [h] at ht'
    rwa [h, traceLength_neg] at ht'
  rw [hu]
  have ha' := actual_axial hL ρ d hd'
  exact axial_read g.val he ha'

include hL in
theorem adjacent_word (o : ℍ) (ho : o ∈ interior C) (j : BoundaryWall C)
    {A : SL(2, ℝ)} (ha : aligned A)
    {g : l.group} (hg : same (matrix o ho j g) A)
    {u : l.group} {x : ℝ} (hu : same (matrix o ho j u) (diagonal (-x))) :
    lengths ρ (label ((δ).symm u) ((δ).symm g)) =
      (traceLength A, traceLength (slide A (-x))) := by
  have hh := hg.mul hu
  rw [← matrix_mul] at hh
  change (physicalLength (ρ.val.hom ((δ).symm g)),
    physicalLength (ρ.val.hom ((δ).symm g * (δ).symm u))) = _
  rw [← map_mul]
  exact Prod.ext (signed_word ρ l hL o ho j ha hg)
    (signed_word ρ l hL o ho j (slide_aligned ha _) hh)

end WP.Geometry.HyperbolicGaps.Normal
