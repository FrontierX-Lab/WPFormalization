import Papers.WP.Proof.Tight.JointCuspSecant
import Papers.WP.Proof.Geometry.ConvexGeodesicBoundaryCrossing
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes

/-! Local finiteness and the next intersection of any two distinct simple
closed geodesics, without a finite-area hypothesis on the marked surface. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspHits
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
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open WP.Geometry.HyperbolicModel.ConvexDomain

variable {Γ : SurfaceGroup} (a b : ActualSimpleOriginalCurve Γ)

local notation "A" => a.val.axis
local notation "τ" => a.val.period
local notation "B" => (fun _ : Fin 1 => b.val)

def times := {s : ℝ | projection Γ ((A) s) ∈ pslAxisTrace Γ b.val}

theorem wall (h : ¬ pslConjugateOrInverse b.val.deck a.val.deck)
    (L : LiftedWall Γ (B)) : Set.Subsingleton {t : ℝ | (A) t ∈ L.val} := by
  intro s hs t ht
  by_contra hn
  obtain ⟨_, d, hd⟩ := L.property
  let c := signedTranslatedPSLAxis b.val d false
  have he : L.val = range c.axis :=
    hd.trans (signedTranslatedPSLAxis_range b.val d false).symm
  have hline := line_range_eq_of_two_points c.axis (A) c.isometry a.val.isometry
    (a.val.isometry.injective.ne hn) (he.subset hs) (he.subset ht)
    (mem_range_self s) (mem_range_self t)
  apply h
  refine ⟨d, ?_⟩
  rcases primitivePSLAxis_deck_eq_or_inv_of_range_eq c a.val hline with e | e
  · exact Or.inl e
  right
  change a.val.deck = (d * b.val.deck * d⁻¹)⁻¹ at e
  rw [e]
  group

theorem finite (h : ¬ pslConjugateOrInverse b.val.deck a.val.deck) (s t : ℝ) :
    (times a b ∩ Icc s t).Finite := by
  let K := (A) '' Icc s t
  have hK : IsCompact K := isCompact_Icc.image a.val.isometry.continuous
  have hf := native_lifted_walls_finite_meeting_compact Γ (B) K hK
  apply (hf.biUnion (fun L _ => (wall a b h L).finite)).subset
  rintro r ⟨hr, hr'⟩
  have hp : (A) r ∈ projection Γ ⁻¹' downstairsCut Γ (B) := mem_iUnion.mpr ⟨0, hr⟩
  rw [preimage_downstairsCut_eq_liftedWalls] at hp
  obtain ⟨L, hL⟩ := mem_iUnion.mp hp
  exact mem_iUnion₂.mpr ⟨L, ⟨_, hL, mem_image_of_mem _ hr'⟩, hL⟩

lemma periodic (s : ℝ) : s + (τ) ∈ times a b ↔ s ∈ times a b := by
  have h := CuspSecant.periodic a s
  change projection Γ ((A) (s + (τ))) = projection Γ ((A) s) at h
  simp only [times, mem_ofPred_eq, h]

theorem subsequent (h : ¬ pslConjugateOrInverse b.val.deck a.val.deck)
    (s : ℝ) (hs : s ∈ times a b) :
    ∃ t ∈ times a b, s < t ∧ t ≤ s + (τ) ∧ ∀ u ∈ Ioo s t, u ∉ times a b := by
  let F := times a b ∩ Ioc s (s + (τ))
  have hf : F.Finite := (finite a b h s (s + (τ))).subset
    (fun _ hu => ⟨hu.1, hu.2.1.le, hu.2.2⟩)
  have hn : F.Nonempty := ⟨_, (periodic a b s).mpr hs,
    lt_add_of_pos_right _ a.val.period_pos, le_rfl⟩
  obtain ⟨t, ⟨ht, hl, hr⟩, hm⟩ := Set.exists_min_image F id hf hn
  refine ⟨t, ht, hl, hr, fun u hu hu' => ?_⟩
  exact (not_le.mpr hu.2) (hm u ⟨hu', hu.1, hu.2.le.trans hr⟩)

end WP.V5.GenuineChildCut.CuspHits
end
