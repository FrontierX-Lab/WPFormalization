import Papers.WP.Proof.Local.DisjointCarriers.PrescribedTrivalentPieceMarking
import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphParentWaists
import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphExactArea
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceFrickeArea

/-! Sew genuine marked trinions at prescribed lengths and twists. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.BorderedWP WP.V5.Local.CoreCover WP.V5.Local.CutTree WP.V5.Local.Joint
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift

/-- Every stable type admits a sewn complete cofinite surface with its
actual simple disjoint cuffs of the prescribed positive lengths. The
literal parent area is the sum of the three-ended cores. -/
theorem exists_actual_sewn_cofinite_surface_and_cuffs
    (g n : ℕ) (h : Stable g n)
    (x : PositiveLengths (pantsDimension g n)) (τ : Fin (pantsDimension g n) → ℝ) :
    ∃ (Γ : CofiniteSurfaceGroup) (a : Fin (pantsDimension g n) → PSLAxis Γ.val),
      coreDomain (Deck Γ.val) = univ ∧
      IsSimpleCut Γ.val a ∧ (∀ i, (a i).period = x.val i) ∧
      (area Γ.val univ).toReal = 2 * Real.pi * (2 * g + n - 2 : ℕ) := by
  obtain ⟨D, hCount, hConn, _, hThree, R, P, hPants, hPieces⟩ :=
    actual_marked_pants_graph_for_stable_type g n h x
  let ρ (c : Fin D.components) := Classical.choice (hPieces c)
  let F := actual_reference_pants_graph_frames D x P ρ τ
  obtain ⟨root, _⟩ := hConn.1
  obtain ⟨q, hRoot, hPaths⟩ := F.exists_placed_graph_identity_routes hConn root
  have hAtlas := ReferencePantsGraphFrames.actual_childCuffAtlas (ρ := ρ)
  obtain ⟨Γ, hDeck, hCore, _, a, hAxis, hDisjoint⟩ :=
    F.actual_cofinite_parent_and_waists q hAtlas root hRoot hPaths
  refine ⟨Γ, a, hCore, ⟨fun i => (hAxis i).2.2.1, fun _ _ hij => hDisjoint hij⟩,
    (fun i => (hAxis i).1), ?_⟩
  have hArea := F.original_parent_area_eq_sum_prescribed_core_areas_of_child_atlas
    q Γ.val hDeck hPaths hAtlas root
  have hTrinion (c : Fin D.components) : (convexCoreArea (markedImage (ρ c))).toReal =
      2 * Real.pi := by
    let Q := markedImage (ρ c)
    let l := classicalLift (Deck Q) Q.property.2
    have hc := hThree c
    have he := actual_reference_pants_marked_convex_core_area
      (Classical.choice (hPants c)) (Classical.choice (hPants c)).stable _ (ρ c) l
    norm_num [hc] at he
    exact he
  have hFinite (i : Fin D.components) (_ : i ∈ Finset.univ) :
      convexCoreArea (markedImage (ρ i)) ≠ ⊤ := (ρ i).property.core_finite
  rw [hArea, ENNReal.toReal_sum hFinite]
  simp_rw [hTrinion]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hCount, nsmul_eq_mul, mul_comm]

end WP.V5.Stage1.DisjointCarriers
