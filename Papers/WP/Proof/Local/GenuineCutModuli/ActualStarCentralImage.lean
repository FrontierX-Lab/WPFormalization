import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarRootReadout
import Papers.WP.Proof.Geometry.OriginalMarkedCut.Pants
import Papers.WP.Proof.Critical.ShortConfigurationRecordingPieceCut
import Papers.WP.Proof.Critical.CutBoundedComponentRealization

/-! The intrinsic star centre agrees in the ambient surface, independently of the SL lift. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.RandomGeometry WP.V5.GenuineChildCut WP.V5.SourceCuspLabels
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w z



open WP.V5.Stage1.OriginalMarkedCut WP.V5.Critical.DisjointPants
open WP.V5.Stage1.MovingEdgeBoundaryCost WP.V5.Stage1.TrueCutExpectation
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {g n k : ℕ} (hs : Stable g n)
  {β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group}
  {T : MulticurveTopology.{u, v, w, z} G H}
  (o : PantsStarOrbit T g n k) (hg : 2 ≤ g) (hn : 2 * k ≤ n)
  {w₀ : ℝ} (p : ActualPoint A hc β (T.cut o.val) w₀)

local notation "B" => A.model g n p.1
local notation "D" => T.cut o.val
local notation "c₀" => (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k+1))
local notation "x₀" => actualLengths A hc β (D) w₀ p
local notation "Q" c:max => actualPiece A hc β (D) w₀ p c
local notation "Δ" => actualDescriptor A hc β (D) w₀ p
local notation "s₀" => (show Stable g n by have := hg; unfold Stable; omega)
open WP.V5.CompetingCuts WP.Critical.PantsCluster WP.Critical

open WP.Critical.ShortConfiguration WP.External.ShortIntrinsicRegionGeometry

theorem star_high_complexity_central (c : Fin (D).components)
    (h : 1 < complexity ((D).genus c) ((D).boundaryCount c)) : c = c₀ := by
  by_contra hne
  let I := pantsOrbitLabelIso T o
  let d : Fin (k+1) := I.vertexEquiv.symm c
  have hd : I.vertexEquiv d = c := I.vertexEquiv.apply_symm_apply _
  have hn : d ≠ 0 := fun h' => hne (hd.symm.trans (congrArg I.vertexEquiv h'))
  let i := d.pred hn
  have hi : I.vertexEquiv i.succ = c := (congrArg I.vertexEquiv (Fin.succ_pred d hn)).trans hd
  have hg₀ : (D).genus c = 0 := by
    rw [←hi,I.genus_eq i.succ]
    simp [pantsCutGraph]
  have hb : (D).boundaryCount c = 3 := by
    rw [←hi,←I.boundaryCount_eq i.succ]
    exact pantsStar_leaf_boundaryCount g n k (pantsOrbitLabel T o) i
  rw [hg₀,hb] at h
  exact (by decide : ¬ 1 < complexity 0 3) h

include hg

set_option maxHeartbeats 1300000 in
-- Identify the region by its actual frontier, then exclude every leaf by its WP surface area.
theorem window_canonical_central_image
    (a : (Δ).Isomorphism (D)) (c : Fin (Δ).components) (hc₀ : a.vertexEquiv c = c₀)
    (hne : (interior (Q c).model.surface.domain).Nonempty)
    (κ : Fin k → H.Primitive g n p.1) (hκ : T.orbitMem o.val p.1 κ)
    (he : ∀ i, A.primitiveEquiv g n p.1 (κ i) = p.2.val.val i)
    (E : CutComponentRealization A T o.val p.1 κ hκ)
    (hE : ∀ b, IntrinsicRegionData (B) (E.piece b)) :
    (Q c).point '' intrinsicInterior (Q c).model =
      (E.piece c₀).point '' intrinsicInterior (E.piece c₀).model := by
  let l := chosenSourceLift (B).surface
  let h₀ := hc g n p.1
  let K := nativeTuple (B) h₀ l p.2.val
  let hi := nativeTuple_injective (B) h₀ l p.2.val
  let hS := nativeTuple_simple (B) h₀ l p.2.val
  let hd := nativeTuple_disjoint (B) h₀ l p.2.val
  let R := OriginalMarkedCut.pieceAt_region (B) h₀ l K hi hS hd (β p.1) c
  have hK (i : Fin k) : OriginalMarkedCut.sourceCurve (B) h₀ l K i =
      A.primitiveEquiv g n p.1 (κ i) := by
    rw [he]
    exact (primitiveEquiv (B).surface h₀ (B).curves l).symm_apply_apply _
  let U := (Q c).point '' intrinsicInterior (Q c).model
  have hu : U ⊆ cutComplement A κ := by
    intro x hx i
    rw [←hK]
    have him := OriginalMarkedCut.pieceAt_image (B) h₀ l K hi hS hd (β p.1) c
    obtain ⟨hp,_⟩ := him.subset hx
    exact hp i
  have hf : frontier U ⊆ ⋃ i, (B).curves.trace (A.primitiveEquiv g n p.1 (κ i)) := by
    apply R.frontier_image.subset.trans
    refine iUnion_subset fun j => ?_
    have hh := OriginalMarkedCut.boundary_eq (B) h₀ l K hi hS hd (β p.1) c j
    exact (congrArg (B).curves.trace (hh.trans (hK _))).subset.trans
      (subset_iUnion (fun i => (B).curves.trace (A.primitiveEquiv g n p.1 (κ i))) _)
  obtain ⟨v,hv,_⟩ := open_region_eq_actual_cut_piece E U (Q c).image_open
    (Q c).image_connected ((hne.image _).image _) hu hf
  have hχ : (Q c).model.negativeEuler = (E.piece v).model.negativeEuler := by
    apply negativeEuler_eq_of_area_eq
    exact R.area_image.symm.trans ((congrArg (B).surface.area hv).trans (hE v).area_image)
  have hg₀ : (Δ).genus c = g := by
    rw [← a.genus_eq,hc₀,(pantsOrbitLabelIso T o).genus_eq (0 : Fin (k+1))]
    simp [pantsCutGraph]
  have heul : (Q c).model.negativeEuler = complexity ((Δ).genus c) ((Δ).boundaryCount c) :=
    OriginalMarkedCut.pieceAt_negativeEuler (B) h₀ l K hi hS hd (β p.1) c
  have hroot : v = c₀ := by
    apply star_high_complexity_central o
    rw [←cutComponent_negativeEuler_eq_complexity E v,←hχ,heul,hg₀]
    unfold complexity
    omega
  exact hroot ▸ hv

end WP.V5.Stage1.LiteralCutTransplant
