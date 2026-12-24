import Papers.WP.Proof.Local.GenuineCutModuli.ActualPantsStarDisintegration
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFixedMarkedPantsFN
import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptoticsStarVolume

/-! Every noncentral factor of the original labelled star is one point of WP mass one. -/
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

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {Ambient : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H} {hc : CompleteAmbient Ambient}
  {SB : SourceBundle Ambient hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (o : PantsStarOrbit T g n r) (x : PositiveLengths r)

local notation "D" => T.cut o.val
local notation "c₀" => (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (r+1))
local notation "LL" c:max => (D).boundaryLengths x.val c
local notation "Q" c:max => G.Moduli ((D).genus c) ((D).boundaryCount c) (LL c)
local notation "μ" c:max => G.wpMeasure ((D).genus c) ((D).boundaryCount c) (LL c)

include W₀ Slices in
theorem original_pants_leaf_unit (m b : ℕ) (hm : m = 0) (hb : b = 3)
    (L₀ : Fin b → ℝ) (hL : ∀ i, 0 ≤ L₀ i) :
    Subsingleton (G.Moduli m b L₀) ∧ G.wpMeasure m b L₀ univ = 1 := by
  subst m b
  have st : Stable 0 3 := by norm_num [Stable]
  let S := W₀.typeData 0 3 st
  let e := (Slices.typeSource 0 3 st).toOriginal L₀ hL
  let _ := BorderedWP.actual_moduli_pants_subsingleton (L := L₀) S.pants
  have hV : wpVolume G 0 3 L₀ = 1 := by
    rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel Ψ G 0 3 L₀ st hL]
    exact pants_boundary_volume_genus_zero_three Ψ L₀
  refine ⟨⟨fun a b => e.symm.injective (Subsingleton.elim _ _)⟩,?_⟩
  have h := congrArg ENNReal.ofReal hV
  rwa [wpVolume,ENNReal.ofReal_toReal (G.finite_volume 0 3 L₀ st hL),ENNReal.ofReal_one] at h

include W₀ Slices in
theorem original_pants_star_unit_leaves (c : Fin (D).components) (h : c ≠ c₀) :
    Subsingleton (Q c) ∧ (μ c) univ = 1 := by
  let I := pantsOrbitLabelIso T o
  let d : Fin (r+1) := I.vertexEquiv.symm c
  have hd : I.vertexEquiv d = c := I.vertexEquiv.apply_symm_apply _
  have hn : d ≠ 0 := fun h' => h (hd.symm.trans (congrArg I.vertexEquiv h'))
  let i := d.pred hn
  have hi : I.vertexEquiv i.succ = c :=
    (congrArg I.vertexEquiv (Fin.succ_pred d hn)).trans hd
  refine original_pants_leaf_unit W₀ Slices _ _ ?_ ?_ _
    (cutLengthFace (D) x c).nonnegative
  · rw [←hi,I.genus_eq i.succ]
    simp [pantsCutGraph]
  · rw [←hi,←I.boundaryCount_eq i.succ]
    exact pantsStar_leaf_boundaryCount g n r (pantsOrbitLabel T o) i

end WP.V5.Stage1.LiteralCutTransplant
