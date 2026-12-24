import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedPolygonSkeletonLocalHomology
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedPolygonInteriorChart
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPPolygonDiskRadialContinuity

/-! The original characteristic disk computes the same marked local class
as the original open polygon interior. -/

noncomputable section

namespace WP.Topology.CanonicalOrientableEuler

open AlgebraicTopology CategoryTheory Hatcher.Relative
open LeanEval.Topology.ClassificationOfSurfaces Metric Set

private def actualWPPolygonDiskCenter : Complex.ClosedUnitDisc := ⟨0, by simp⟩

private abbrev ActualWPPolygonPuncturedDisk :=
  ↥(({actualWPPolygonDiskCenter} : Set Complex.ClosedUnitDisc)ᶜ)

private abbrev ActualWPPolygonPuncturedModel (p : ℕ) :=
  ↥(({actualClosedPolygonCenter p} : Set (Model p 0))ᶜ)

private def actualWPPolygonDiskBoundary : Set Complex.ClosedUnitDisc := {x | ‖x.val‖ = 1}

private def actualWPPolygonCharacteristic (p : ℕ) : C(Complex.ClosedUnitDisc, Model p 0) :=
  ⟨Quot.mk (OrientableRel p 0), continuous_quot_mk⟩

/-- The original characteristic disk and its actual oriented boundary. -/
def actualWPClosedPolygonCharacteristicPair : TopPair :=
  TopPair.ofSubset (X := TopCat.of Complex.ClosedUnitDisc) actualWPPolygonDiskBoundary

/-- The checked original cell maps its boundary to exactly the original
skeletal subspace of the same polygon. -/
def actualWPClosedPolygonCharacteristicToSkeletonPair (p : ℕ) (hp : 1 ≤ p) :
    actualWPClosedPolygonCharacteristicPair ⟶ actualWPClosedPolygonSkeletonPair p := by
  let f := actualWPPolygonCharacteristic p
  let g : C(actualWPPolygonDiskBoundary, skeleton p 0) :=
    ⟨fun x => ⟨f x.val, (quotient_mem_skeleton p 0 (.inl hp) x.val).2 x.property⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom g) (by ext x; rfl)

/-- Before taking the quotient, the boundary of the actual characteristic
disk lies in the puncture at its original marked center. -/
def actualWPClosedPolygonCharacteristicDiskToLocalPair :
    actualWPClosedPolygonCharacteristicPair ⟶
      puncturedPair (TopCat.of Complex.ClosedUnitDisc) actualWPPolygonDiskCenter := by
  let h : ∀ x : ↥actualWPPolygonDiskBoundary,
      x.val ∈ ({actualWPPolygonDiskCenter} : Set Complex.ClosedUnitDisc)ᶜ := by
    intro x
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hx
    have hVal : x.val.val = 0 := congrArg Subtype.val hx
    have hNorm := x.property
    change ‖x.val.val‖ = 1 at hNorm
    rw [hVal, norm_zero] at hNorm
    exact zero_ne_one hNorm
  let f : C(↥actualWPPolygonDiskBoundary, ActualWPPolygonPuncturedDisk) :=
    ⟨fun x => ⟨x.val, h x⟩, continuous_subtype_val.subtype_mk h⟩
  exact TopPair.ofHom (𝟙 _) (TopCat.ofHom f) (by ext x; rfl)

private theorem characteristicDiskToLocal_left_value (x : ↥actualWPPolygonDiskBoundary) :
    (actualWPClosedPolygonCharacteristicDiskToLocalPair.left x).val = x.val :=
  rfl

private theorem characteristicDiskToLocal_fst :
    TopPair.Hom.fst actualWPClosedPolygonCharacteristicDiskToLocalPair =
      𝟙 (TopCat.of Complex.ClosedUnitDisc) :=
  rfl

/-- The actual original disk quotient maps the two point-punctured pairs.
The interior singleton fiber is used at the specific original center. -/
def actualWPClosedPolygonCharacteristicToPolygonLocalPair (p : ℕ) (hp : 1 ≤ p) :
    puncturedPair (TopCat.of Complex.ClosedUnitDisc) actualWPPolygonDiskCenter ⟶
      puncturedPair (TopCat.of (Model p 0)) (actualClosedPolygonCenter p) := by
  let f := actualWPPolygonCharacteristic p
  let h : ∀ x : ActualWPPolygonPuncturedDisk,
      f x.val ∈ ({actualClosedPolygonCenter p} : Set (Model p 0))ᶜ := by
    intro x
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hx
    have hCenter : ‖actualWPPolygonDiskCenter.val‖ < 1 := by
      simp [actualWPPolygonDiskCenter]
    exact x.property ((quotient_interior_injective p 0 (.inl hp) _ _ hCenter hx.symm).symm)
  let g : C(ActualWPPolygonPuncturedDisk, ActualWPPolygonPuncturedModel p) :=
    ⟨fun x => ⟨f x.val, h x⟩, (f.continuous.comp continuous_subtype_val).subtype_mk h⟩
  exact TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom g) (by ext x; rfl)

/-- The actual characteristic map and the actual puncturing maps form a
commutative square of pairs, including the literal marked boundary maps. -/
theorem actualWPClosedPolygonCharacteristic_local_square (p : ℕ) (hp : 1 ≤ p) :
    actualWPClosedPolygonCharacteristicToSkeletonPair p hp ≫
        actualWPClosedPolygonSkeletonToLocalPair p hp =
      actualWPClosedPolygonCharacteristicDiskToLocalPair ≫
        actualWPClosedPolygonCharacteristicToPolygonLocalPair p hp := by
  apply MorphismProperty.Arrow.Hom.ext
  · apply TopCat.ext
    intro x
    apply Subtype.ext
    change (((actualWPClosedPolygonSkeletonToLocalPair p hp).left)
        (((actualWPClosedPolygonCharacteristicToSkeletonPair p hp).left) x)).val =
      (((actualWPClosedPolygonCharacteristicToPolygonLocalPair p hp).left)
        (actualWPClosedPolygonCharacteristicDiskToLocalPair.left x)).val
    rfl
  · apply TopCat.ext
    intro x
    rfl

private def actualWPPolygonInteriorToDisk (x : actualWPClosedPolygonInterior) :
    Complex.ClosedUnitDisc := ⟨x.val, ball_subset_closedBall x.property⟩

private theorem actualWPPolygonInteriorToDisk_openEmbedding :
    _root_.Topology.IsOpenEmbedding actualWPPolygonInteriorToDisk := by
  let U : Set Complex.ClosedUnitDisc := (Subtype.val : Complex.ClosedUnitDisc → ℂ) ⁻¹'
    ball (0 : ℂ) 1
  have hU : IsOpen U := isOpen_ball.preimage continuous_subtype_val
  let E : actualWPClosedPolygonInterior ≃ₜ U :=
    { toFun := fun x => ⟨actualWPPolygonInteriorToDisk x, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext (Subtype.ext rfl)
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact hU.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding

private def actualWPPuncturedOpenEmbeddingPairMap {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : _root_.Topology.IsOpenEmbedding f) (x : X) :
    puncturedPair (TopCat.of X) x ⟶ puncturedPair (TopCat.of Y) (f x) := by
  let h : f x ∈ Set.range f := ⟨x, rfl⟩
  let E : X ≃ₜ Set.range f := hf.toIsEmbedding.toHomeomorph
  have he : E x = ⟨f x, h⟩ := Subtype.ext rfl
  exact (puncturedPairIso (X := TopCat.of X) (Y := TopCat.of (Set.range f)) E he).hom ≫
    localHomologyOpenNeighborhoodPairHom (X := TopCat.of Y) (f x) (Set.range f) h

private theorem actualWPPuncturedOpenEmbeddingPairMap_isIso {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] {f : X → Y}
    (hf : _root_.Topology.IsOpenEmbedding f) (x : X) (n : ℕ) :
    IsIso ((homologyFunctor (AddCommGrpCat.of ℤ) n).map
      (actualWPPuncturedOpenEmbeddingPairMap hf x)) := by
  dsimp only [actualWPPuncturedOpenEmbeddingPairMap]
  rw [Functor.map_comp]
  apply IsIso.comp_isIso'
  · infer_instance
  · change IsIso (localHomologyOpenNeighborhoodMap (X := TopCat.of Y)
      (f x) (Set.range f) ⟨x, rfl⟩ (AddCommGrpCat.of ℤ) n)
    exact localHomologyOpenNeighborhoodMap_isIso_of_t1 (X := TopCat.of Y)
      (f x) (Set.range f) ⟨x, rfl⟩ hf.isOpen_range (AddCommGrpCat.of ℤ) n

/-- The actual characteristic quotient induces an isomorphism on local
integral homology at the center, since its open interior is one sheet. -/
theorem actualWPClosedPolygonCharacteristicToPolygonLocal_homology_isIso
    (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    IsIso ((homologyFunctor (AddCommGrpCat.of ℤ) n).map
      (actualWPClosedPolygonCharacteristicToPolygonLocalPair p hp)) := by
  let x : actualWPClosedPolygonInterior := ⟨0, mem_ball_self one_pos⟩
  let a := actualWPPuncturedOpenEmbeddingPairMap actualWPPolygonInteriorToDisk_openEmbedding x
  let b := actualWPPuncturedOpenEmbeddingPairMap
    (actualWPClosedPolygonInteriorInclusion_isOpenEmbedding p hp) x
  let _ := CanonicalOrientableBoundary.orientable_quotient_t2 p 0 (.inl hp)
  let H := homologyFunctor (AddCommGrpCat.of ℤ) n
  have hIsoA : IsIso (H.map a) := actualWPPuncturedOpenEmbeddingPairMap_isIso
    actualWPPolygonInteriorToDisk_openEmbedding x n
  have hIsoB : IsIso (H.map b) := actualWPPuncturedOpenEmbeddingPairMap_isIso
    (actualWPClosedPolygonInteriorInclusion_isOpenEmbedding p hp) x n
  have h : a ≫ actualWPClosedPolygonCharacteristicToPolygonLocalPair p hp = b := by
    apply MorphismProperty.Arrow.Hom.ext
    · apply TopCat.ext
      intro y
      apply Subtype.ext
      change (((actualWPClosedPolygonCharacteristicToPolygonLocalPair p hp).left) (a.left y)).val =
        (b.left y).val
      rfl
    · apply TopCat.ext
      intro y
      rfl
  have hFactor : H.map a ≫ H.map (actualWPClosedPolygonCharacteristicToPolygonLocalPair p hp) =
      H.map b := (H.map_comp _ _).symm.trans (congrArg H.map h)
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ hIsoA hIsoB hFactor

private theorem actualWPPolygonPuncturedDisk_ne_zero (x : ActualWPPolygonPuncturedDisk) :
    x.val.val ≠ 0 := fun h => x.property (Subtype.ext h)

private theorem actualWPPolygonPuncturedDiskRadial_continuous :
    Continuous (fun u : unitInterval × ActualWPPolygonPuncturedDisk =>
      actualPolygonDiskRadial u.1 u.2.val) := by
  let U : Set (unitInterval × Complex.ClosedUnitDisc) := {u | u.2.val ≠ 0}
  let i (u : unitInterval × ActualWPPolygonPuncturedDisk) : U :=
    ⟨(u.1, u.2.val), actualWPPolygonPuncturedDisk_ne_zero u.2⟩
  have hi : Continuous i :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  exact (continuousOn_iff_continuous_domRestrict.mp actualPolygonDiskRadial_continuousOn).comp hi

private theorem actualWPClosedPolygonCharacteristicDiskToLocal_homology_isIso (n : ℕ) :
    IsIso ((homologyFunctor (AddCommGrpCat.of ℤ) n).map
      actualWPClosedPolygonCharacteristicDiskToLocalPair) := by
  apply homologyMap_isIso_of_components
  · intro k
    let H := (singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)
    let X := TopCat.of actualWPPolygonDiskBoundary
    let Y := TopCat.of ActualWPPolygonPuncturedDisk
    let j : X ⟶ Y := TopPair.Hom.snd actualWPClosedPolygonCharacteristicDiskToLocalPair
    let r : Y ⟶ X := TopCat.ofHom
      ⟨fun z => ⟨actualPolygonDiskRadial 1 z.val,
        actualPolygonDiskRadial_at_one_norm z.val (actualWPPolygonPuncturedDisk_ne_zero z)⟩,
        (actualWPPolygonPuncturedDiskRadial_continuous.comp
          (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    have hj : j ≫ r = 𝟙 X := by
      apply TopCat.ext
      intro x
      apply Subtype.ext
      change actualPolygonDiskRadial 1 (j x).val = x.val
      rw [show (j x).val = x.val from characteristicDiskToLocal_left_value x]
      exact actualPolygonDiskRadial_boundary 1 x.val x.property
    let h : TopCat.Homotopy (𝟙 Y) (r ≫ j) :=
      { toFun := fun u => ⟨actualPolygonDiskRadial u.1 u.2.val, fun h₀ =>
          actualPolygonDiskRadial_nonzero u.1 u.2.val
            (actualWPPolygonPuncturedDisk_ne_zero u.2) (congrArg Subtype.val h₀)⟩
        continuous_toFun := actualWPPolygonPuncturedDiskRadial_continuous.subtype_mk _
        map_zero_left := fun z => Subtype.ext (actualPolygonDiskRadial_at_zero z.val)
        map_one_left := fun z => by
          apply Subtype.ext
          change actualPolygonDiskRadial 1 z.val = (j (r z)).val
          exact (characteristicDiskToLocal_left_value (r z)).symm }
    have hr : H.map (𝟙 Y) = H.map (r ≫ j) :=
      h.congr_homologyMap_singularChainComplexFunctor (AddCommGrpCat.of ℤ) k
    change IsIso (H.map j)
    refine ⟨⟨H.map r, ?_, ?_⟩⟩
    · rw [← H.map_comp, hj, H.map_id]
    · rw [← H.map_comp, ← hr, H.map_id]
  · intro k
    let H := (singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)
    let X := TopCat.of Complex.ClosedUnitDisc
    let j : X ⟶ X := TopPair.Hom.fst actualWPClosedPolygonCharacteristicDiskToLocalPair
    change IsIso (H.map j)
    have hj : j = 𝟙 X := characteristicDiskToLocal_fst
    have hMap : H.map j = 𝟙 (H.obj X) := (congrArg H.map hj).trans (H.map_id X)
    exact (congrArg (fun f : H.obj X ⟶ H.obj X => IsIso f) hMap).mpr inferInstance

/-- The characteristic disk induces the original skeletal relative class
isomorphism. Both sides restrict to the same marked local class. -/
theorem actualWPClosedPolygonCharacteristicToSkeleton_homology_isIso
    (p : ℕ) (hp : 1 ≤ p) (n : ℕ) :
    IsIso ((homologyFunctor (AddCommGrpCat.of ℤ) n).map
      (actualWPClosedPolygonCharacteristicToSkeletonPair p hp)) := by
  let H := homologyFunctor (AddCommGrpCat.of ℤ) n
  let _ : IsIso (H.map (actualWPClosedPolygonSkeletonToLocalPair p hp)) :=
    actualWPClosedPolygonSkeletonToLocal_homology_isIso p hp n
  let _ : IsIso (H.map actualWPClosedPolygonCharacteristicDiskToLocalPair) :=
    actualWPClosedPolygonCharacteristicDiskToLocal_homology_isIso n
  let _ : IsIso (H.map (actualWPClosedPolygonCharacteristicToPolygonLocalPair p hp)) :=
    actualWPClosedPolygonCharacteristicToPolygonLocal_homology_isIso p hp n
  have h := congrArg H.map (actualWPClosedPolygonCharacteristic_local_square p hp)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact IsIso.of_isIso_fac_right h

end WP.Topology.CanonicalOrientableEuler
