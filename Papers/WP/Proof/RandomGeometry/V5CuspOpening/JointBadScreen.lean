import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkedBadMean

/-! A common measurable degree-one chart gives a joint marked rejection
indicator. A rejected cap may include a chart remainder. Tests are
evaluated on the actual child-moduli length face. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
universe u v w

namespace WP.V5.CuspOpening

/-- A sufficient geometric certificate: the old cutoff passes and the
specific normalized tile is below its height envelope. The range of the
common opening chart is part of the certificate. -/
def jointOpeningReject {X Y : Type*}
    (opening : ℝ × X → Y) (oldBad : Set X) (tileHeight : X → ℝ)
    (H : ℝ → ℝ) : Set Y :=
  (opening '' {p | p.2 ∉ oldBad ∧ tileHeight p.2 ≤ H p.1})ᶜ

/-- The condition on the opening is its independent geometric chart
embedding. No measurability of cutoff existence is inferred here. -/
theorem measurable_joint_opening_reject {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (opening : ℝ × X → Y) (hEmb : MeasurableEmbedding opening)
    (oldBad : Set X) (hBad : MeasurableSet oldBad)
    (tileHeight : X → ℝ) (hTile : Measurable tileHeight)
    (H : ℝ → ℝ) (hH : Measurable H) :
    MeasurableSet (jointOpeningReject opening oldBad tileHeight H) := by
  apply (hEmb.measurableSet_image.mpr _).compl
  exact (measurable_snd hBad).compl.inter
    (measurableSet_le (hTile.comp measurable_snd) (hH.comp measurable_fst))

/-- Under a single actual opening, failure implies the old bad screen
or its physical height violation. This implication itself needs no
measurability or injectivity assumption. -/
theorem joint_opening_reject_preimage_subset {X Y : Type*}
    (opening : ℝ × X → Y) (oldBad : Set X) (tileHeight : X → ℝ) (H : ℝ → ℝ)
    (L : ℝ) :
    (fun X => opening (L,X)) ⁻¹' (jointOpeningReject opening oldBad tileHeight H) ⊆
      oldBad ∪ {X | H L < tileHeight X} := by
  intro x hx
  by_contra hn
  have hp : (L,x) ∈ {p : ℝ × X | p.2 ∉ oldBad ∧ tileHeight p.2 ≤ H p.1} :=
    ⟨fun h => hn (.inl h),le_of_not_gt (fun h => hn (.inr h))⟩
  exact hx (mem_image_of_mem _ hp)

end WP.V5.CuspOpening

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.CuspOpening

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W0 : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W0)
  {n : ℕ} (D : MulticurveCutData n 1) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- The actual one-cut moduli see the physical waist length and the
genuine selected moduli class simultaneously. -/
def cutChildJointCoordinate (c : Fin D.components)
    (t : CutModuli (W0:=W0) (D:=D) Slices st) : ℝ × PieceTotal W0 D st c :=
  (t.1.val 0,(cutModuliToTotal W0 Slices D st t).2 c)

theorem measurable_cut_child_joint_coordinate (c : Fin D.components) :
    Measurable (cutChildJointCoordinate Slices D st c) := by
  have hM : Measurable (cutModuliToTotal W0 Slices D st) := comap_measurable _
  exact ((measurable_pi_apply (0:Fin 1)).comp (measurable_fst.comp hM)).prodMk
    (measurable_snd.comp hM).eval

/-- The same joint certificate restricted to the exact physical
conditional WP law, with all original boundary/cusp labels. -/
def cutChildJointFibre (c : Fin D.components) (S : Set (ℝ × PieceTotal W0 D st c))
    (x : PositiveLengths 1) :
    Set (G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)) :=
  {Y | (x.val 0,WP.V5.Local.BorderedSource.moduliSlice (pieceReference W0 D st c)
      (cutLengthFace D x c) (((Slices.typeSource _ _ (st c)).toOriginal _
        (cutLengthFace D x c).nonnegative).symm Y)) ∈ S}

theorem measurable_cut_child_joint_fibre (c : Fin D.components)
    (S : Set (ℝ × PieceTotal W0 D st c)) (hS : MeasurableSet S) (x : PositiveLengths 1) :
    MeasurableSet (cutChildJointFibre Slices D st c S x) := by
  have hE := ((Slices.typeSource _ _ (st c)).toOriginal _
    (cutLengthFace D x c).nonnegative).symm.measurable
  exact (measurable_const.prodMk
    ((measurable_moduliSlice (pieceReference W0 D st c) (cutLengthFace D x c)).comp hE)) hS

theorem measurable_cut_child_joint_bad_test (c : Fin D.components)
    (S : Set (ℝ × PieceTotal W0 D st c)) (hS : MeasurableSet S) :
    Measurable (badCutChildTest Slices D st c (cutChildJointFibre Slices D st c S)) := by
  have hm := measurable_cut_child_joint_coordinate Slices D st c hS
  have he : badCutChildTest Slices D st c (cutChildJointFibre Slices D st c S) =
      ((cutChildJointCoordinate Slices D st c) ⁻¹' S).indicator (fun _ => 1) := by
    funext t
    by_cases h : t ∈ (cutChildJointCoordinate Slices D st c) ⁻¹' S
    · have hF : t.2 c ∈ cutChildJointFibre Slices D st c S t.1 := h
      simp only [badCutChildTest,indicator_of_mem hF,indicator_of_mem h]
    · have hF : t.2 c ∉ cutChildJointFibre Slices D st c S t.1 := h
      simp only [badCutChildTest,indicator_of_notMem hF,indicator_of_notMem h]

  rw [he]
  exact measurable_const.indicator hm

end WP.V5.DenseCapCount
