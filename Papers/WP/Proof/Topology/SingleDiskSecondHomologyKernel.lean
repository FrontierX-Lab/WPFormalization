import Papers.WP.Proof.Topology.RationalSingleDiskSingularEuler

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Set Metric
open WP.Topology.RationalMayerVietoris

namespace WP.Topology.RationalSingleDisk

variable {X V J : Type} [TopologicalSpace X] (d : RationalNativeGraph.Data X V J)
variable [T2Space X] (c : Attachment X d.carrier)

/-- The attaching map is the restriction of the original characteristic map. -/
def attachingBoundary : C(Sphere, d.carrier) :=
  ⟨fun x => ⟨c.characteristic x.val, c.boundary_maps x.property⟩,
    (c.continuous.mono sphere_subset_closedBall).domRestrict.subtype_mk _⟩

/-- The actual radial normalization on the original annular overlap. -/
def overlapDirection : C(↥(neighborhood c ∩ openCell c), Sphere) :=
  (overlapHomotopyEquiv c).toFun

lemma overlapDirection_value (x : Annulus) :
    (overlapDirection d c (overlapAnnulusHomeomorph c x)).val = ‖x.val‖⁻¹ • x.val := by
  change ‖((overlapAnnulusHomeomorph c).symm
    (overlapAnnulusHomeomorph c x)).val‖⁻¹ •
      ((overlapAnnulusHomeomorph c).symm (overlapAnnulusHomeomorph c x)).val = _
  rw [Homeomorph.symm_apply_apply]

/-- This compares actual continuous maps, before applying any homology functor. -/
lemma overlap_retraction_attaching :
    (neighborhoodHomotopyEquiv c).toFun.comp
      (subsetInclusion (X := TopCat.of X)
        (inter_subset_left : neighborhood c ∩ openCell c ⊆ neighborhood c)).hom =
        (attachingBoundary d c).comp (overlapDirection d c) := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨p, rfl⟩ := (overlapAnnulusHomeomorph c).surjective x
  let u : OuterDisk := ⟨⟨p.val, mem_closedBall_zero_iff.mpr
    (p.property.2.trans radii.2.2).le⟩, p.property.1⟩
  have hp : (⟨(overlapAnnulusHomeomorph c p).val,
      (overlapAnnulusHomeomorph c p).property.1⟩ : neighborhood c) =
        neighborhoodParameterMap c u := by
    apply Subtype.ext
    rfl
  apply Subtype.ext
  change (radialHomotopy c (1, (⟨(overlapAnnulusHomeomorph c p).val,
    (overlapAnnulusHomeomorph c p).property.1⟩ : neighborhood c))).val =
    c.characteristic ((overlapDirection d c (overlapAnnulusHomeomorph c p)).val)
  rw [hp, radialHomotopy_parameter, neighborhoodParameterMap_value,
    overlapDirection_value]
  change c.characteristic (radialScale 1 u • p.val) = _
  congr 1
  simp [radialScale, u]

/-- The actual annulus-to-neighborhood map induces the attaching homology map. -/
lemma overlap_attaching_homology :
    RationalHomology.map
      (subsetInclusion (X := TopCat.of X)
        (inter_subset_left : neighborhood c ∩ openCell c ⊆ neighborhood c)).hom 1 ≫
        (nearHomologyIso c 1).hom =
      (RationalHomology.homotopyEquivIso (overlapHomotopyEquiv c) 1).hom ≫
        RationalHomology.map (attachingBoundary d c) 1 := by
  exact (RationalHomology.map_comp _ _ 1).symm.trans
    ((congrArg (fun f => RationalHomology.map f 1) (overlap_retraction_attaching d c)).trans
      (RationalHomology.map_comp _ _ 1))

variable [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace J] [DiscreteTopology J]
variable [Finite V] [Finite J]

/-- Use the original MV connecting map, with the genuine annulus normalization. -/
def secondToSphere : RationalHomology.group X 2 →ₗ[ℚ] RationalHomology.group Sphere 1 :=
  (RationalHomology.homotopyEquivIso (overlapHomotopyEquiv c) 1).hom.hom.comp
    (connecting (TopCat.of X) (neighborhood c) (openCell c) (cover c) 1).hom

lemma secondToSphere_injective : Function.Injective (secondToSphere d c) :=
  (RationalHomology.homotopyEquivIso (overlapHomotopyEquiv c) 1).toLinearEquiv.injective.comp
    ((ModuleCat.mono_iff_injective _).mp (second_mono d c))

omit [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace J] [DiscreteTopology J]
  [Finite V] [Finite J] in
lemma leftMap_eq_zero_iff (x : overlapHomology c 1) :
    leftMap (TopCat.of X) (neighborhood c) (openCell c) 1 x = 0 ↔
      RationalHomology.map (attachingBoundary d c) 1
        ((RationalHomology.homotopyEquivIso (overlapHomotopyEquiv c) 1).hom x) = 0 := by
  let L := leftMap (TopCat.of X) (neighborhood c) (openCell c) 1
  have ha := congrArg (fun f : overlapHomology c 1 ⟶ RationalHomology.group d.carrier 1 => f x)
    (overlap_attaching_homology d c)
  simp only [ModuleCat.comp_apply] at ha
  have hf := congrArg (fun f : overlapHomology c 1 ⟶ nearHomology c 1 => f x)
    (leftMap_fst (TopCat.of X) (neighborhood c) (openCell c) 1)
  simp only [ModuleCat.comp_apply] at hf
  have h : (nearHomologyIso c 1).hom ((biprod.fst : piecesHomology c 1 ⟶ _ ) (L x)) =
      RationalHomology.map (attachingBoundary d c) 1
        ((RationalHomology.homotopyEquivIso (overlapHomotopyEquiv c) 1).hom x) := by
    rw [show L = leftMap (TopCat.of X) (neighborhood c) (openCell c) 1 from rfl, hf]
    exact ha
  constructor
  · intro hx
    rw [← h, show L x = 0 from hx, map_zero, map_zero]
  · intro hx
    have hz : (biprod.fst : piecesHomology c 1 ⟶ nearHomology c 1) (L x) = 0 := by
      apply (nearHomologyIso c 1).toLinearEquiv.injective
      exact h.trans (hx.trans (map_zero _).symm)
    have hs : (biprod.snd : piecesHomology c 1 ⟶ cellHomology c 1) = 0 :=
      (cell_positive_isZero c 1 (by decide)).eq_of_tgt _ _
    have ht := congrArg (fun f : piecesHomology c 1 ⟶ piecesHomology c 1 => f (L x))
      (biprod.total : (biprod.fst : piecesHomology c 1 ⟶ _) ≫ biprod.inl +
        (biprod.snd : piecesHomology c 1 ⟶ _) ≫ biprod.inr = 𝟙 _)
    simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply, hs,
      ModuleCat.hom_zero,
      LinearMap.zero_apply,
      hz, map_zero, add_zero, ModuleCat.id_apply] using ht.symm

omit [TopologicalSpace V] [DiscreteTopology V] [TopologicalSpace J] [DiscreteTopology J]
  [Finite V] [Finite J] in
lemma secondToSphere_range : LinearMap.range (secondToSphere d c) =
    LinearMap.ker (RationalHomology.map (attachingBoundary d c) 1).hom := by
  have he : LinearMap.range
      (connecting (TopCat.of X) (neighborhood c) (openCell c) (cover c) 1).hom =
        LinearMap.ker (leftMap (TopCat.of X) (neighborhood c) (openCell c) 1).hom :=
    (exact_left (TopCat.of X) (neighborhood c) (openCell c) (cover c) 1).moduleCat_range_eq_ker
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    apply (leftMap_eq_zero_iff d c _).mp
    exact he.le ⟨y, rfl⟩
  · intro hx
    change RationalHomology.map (attachingBoundary d c) 1 x = 0 at hx
    let y := (RationalHomology.homotopyEquivIso (overlapHomotopyEquiv c) 1).inv x
    have hy : leftMap (TopCat.of X) (neighborhood c) (openCell c) 1 y = 0 := by
      apply (leftMap_eq_zero_iff d c y).mpr
      simpa only [y, Iso.inv_hom_id_apply] using hx
    obtain ⟨z, hz⟩ := he.ge hy
    refine ⟨z, ?_⟩
    change (RationalHomology.homotopyEquivIso (overlapHomotopyEquiv c) 1).hom
      (connecting (TopCat.of X) (neighborhood c) (openCell c) (cover c) 1 z) = x
    rw [hz]
    exact (RationalHomology.homotopyEquivIso (overlapHomotopyEquiv c) 1).inv_hom_id_apply x

/-- Native singular H₂ is the kernel of the native attaching H₁ map. -/
def secondAttachingKernelEquiv : RationalHomology.group X 2 ≃ₗ[ℚ]
    LinearMap.ker (RationalHomology.map (attachingBoundary d c) 1).hom :=
  (LinearEquiv.ofInjective (secondToSphere d c) (secondToSphere_injective d c)).trans
    (LinearEquiv.ofEq _ _ (secondToSphere_range d c))

@[simp] lemma secondAttachingKernelEquiv_value (x : RationalHomology.group X 2) :
    (secondAttachingKernelEquiv d c x).val = secondToSphere d c x := rfl

/-- The old MV coordinate, with no assertion of a geometric positive orientation. -/
def sphereH1Coordinates : RationalHomology.group Sphere 1 ≅ RationalHomology.coefficient :=
  RationalHomology.homotopyEquivIso
    RationalCircle.circleBoundaryHomeomorph.symm.toHomotopyEquiv 1 ≪≫ RationalCircle.circleH1Iso

/-- A genuine scalar boundary operator obtained from the actual attaching map. -/
def scalarBoundaryOperator : ℚ →ₗ[ℚ] RationalHomology.group d.carrier 1 :=
  (RationalHomology.map (attachingBoundary d c) 1).hom.comp sphereH1Coordinates.inv.hom

attribute [local irreducible] sphereH1Coordinates

/-- Coordinate transport on kernels uses the actual old sphere-H₁ isomorphism. -/
def attachingScalarKernelEquiv :
    LinearMap.ker (RationalHomology.map (attachingBoundary d c) 1).hom ≃ₗ[ℚ]
      LinearMap.ker (scalarBoundaryOperator d c) where
  toFun x := ⟨sphereH1Coordinates.hom x.val, by
    change RationalHomology.map (attachingBoundary d c) 1
      (sphereH1Coordinates.inv (sphereH1Coordinates.hom x.val)) = 0
    rw [Iso.hom_inv_id_apply]
    exact x.property⟩
  invFun x := ⟨sphereH1Coordinates.inv x.val, x.property⟩
  left_inv x := Subtype.ext (sphereH1Coordinates.hom_inv_id_apply x.val)
  right_inv x := by
    apply Subtype.ext
    change sphereH1Coordinates.hom (sphereH1Coordinates.inv (x.val : ℚ)) = (x.val : ℚ)
    exact sphereH1Coordinates.toLinearEquiv.apply_symm_apply (x.val : ℚ)
  map_add' x y := Subtype.ext (map_add sphereH1Coordinates.hom.hom x.val y.val)
  map_smul' a x := Subtype.ext (map_smul sphereH1Coordinates.hom.hom a x.val)

/-- The fixed native singular H₂, expressed as a kernel over ℚ. -/
def secondScalarKernelEquiv : RationalHomology.group X 2 ≃ₗ[ℚ]
    LinearMap.ker (scalarBoundaryOperator d c) :=
  (secondAttachingKernelEquiv d c).trans (attachingScalarKernelEquiv d c)

include d c in
lemma second_finrank_le_one : Module.finrank ℚ (RationalHomology.group X 2) ≤ 1 := by
  let := sphereH1Coordinates.symm.toLinearEquiv.finiteDimensional
  have he : Module.finrank ℚ (RationalHomology.group Sphere 1) = 1 := by
    rw [sphereH1Coordinates.toLinearEquiv.finrank_eq]
    exact Module.finrank_self ℚ
  simpa only [he] using
    (LinearMap.finrank_le_finrank_of_injective (secondToSphere_injective d c))

end WP.Topology.RationalSingleDisk
