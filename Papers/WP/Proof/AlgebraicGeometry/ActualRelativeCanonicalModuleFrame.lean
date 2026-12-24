import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalAtlasGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCanonicalTransitionUnits

/-! The principal frame chosen in the original affine module can be used
on its literal affine image, with its original localized coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}}

/-- A frame of the original canonical module on its actual affine domain. -/
structure ActualRelativeCanonicalModuleFrame (p : X ⟶ Spec (CommRingCat.of R)) (x : X) where
  ring : CommRingCat.{0}
  ground : Algebra R ring
  toOriginal : Spec ring ⟶ X
  openImmersion : IsOpenImmersion toOriginal
  point : x ∈ Set.range toOriginal
  projection_eq :
    letI := ground
    toOriginal ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R ring))
  line :
    letI := ground
    ActualRelativeAffineCanonicalLine R ring
  frame :
    letI := ground
    ring ≃ₗ[ring] line.coefficientModule

namespace ActualRelativeCanonicalModuleFrame

variable {p : X ⟶ Spec (CommRingCat.of R)} {x : X} (F : ActualRelativeCanonicalModuleFrame p x)

instance toOriginal_openImmersion : IsOpenImmersion F.toOriginal := F.openImmersion

/-- The original affine frame image has exactly the chosen original point. -/
abbrev originalOpen : X.Opens := F.toOriginal.opensRange

theorem originalOpen_mem : x ∈ F.originalOpen := F.point

theorem originalOpen_isAffine : IsAffineOpen F.originalOpen := isAffineOpen_opensRange F.toOriginal

/-- The map from an actual original affine subopen to the original frame. -/
def fromAffineOpen {W : X.Opens} (hW : IsAffineOpen W) (h : W ≤ F.originalOpen) :
    Spec Γ(X, W) ⟶ Spec F.ring :=
  hW.isoSpec.inv ≫ X.homOfLE h ≫ F.toOriginal.isoOpensRange.inv

instance fromAffineOpen_isOpenImmersion {W : X.Opens} (hW : IsAffineOpen W)
    (h : W ≤ F.originalOpen) :
    IsOpenImmersion (F.fromAffineOpen hW h) := by
  unfold fromAffineOpen
  infer_instance

@[reassoc, simp] theorem fromAffineOpen_comp {W : X.Opens} (hW : IsAffineOpen W)
    (h : W ≤ F.originalOpen) : F.fromAffineOpen hW h ≫ F.toOriginal = hW.fromSpec := by
  simp only [fromAffineOpen, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp, Scheme.homOfLE_ι]
  exact hW.isoSpec_inv_ι

/-- The ring map of an actual inclusion is the restriction map of the
original scheme's structure sheaf. -/
theorem actualAffineSubopenMap_eq_Spec_map {W V : X.Opens} (hW : IsAffineOpen W)
    (hV : IsAffineOpen V) (h : V ≤ W) :
    actualAffineSubopenMap hW hV h = Spec.map (X.presheaf.map (homOfLE h).op) := by
  apply (cancel_mono hW.fromSpec).mp
  rw [actualAffineSubopenMap_comp, hW.map_fromSpec hV (homOfLE h).op]

/-- A smaller original open acts by the same map back to the original
principal frame. -/
theorem fromAffineOpen_subopen {W V : X.Opens} (hW : IsAffineOpen W)
    (hV : IsAffineOpen V) (h : V ≤ W) (k : W ≤ F.originalOpen) :
    actualAffineSubopenMap hW hV h ≫ F.fromAffineOpen hW k = F.fromAffineOpen hV (h.trans k) := by
  apply (cancel_mono F.toOriginal).mp
  simp only [Category.assoc, fromAffineOpen_comp, actualAffineSubopenMap_comp]

end ActualRelativeCanonicalModuleFrame

/-- Each point of the proper nodal original family has a genuinely affine
principal frame with its literal localized canonical coefficient module. -/
theorem exists_actualRelativeCanonicalModuleFrame_arbitraryBase
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hNodal : ∀ (K : Type) [Field K] (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)),
      AtWorstNodal (pullback.snd p f)) (x : X) :
    Nonempty (ActualRelativeCanonicalModuleFrame p x) := by
  obtain ⟨K⟩ := actualRelativeCanonicalAffineChart_cover_arbitraryBase p hNodal x
  obtain ⟨z, hz⟩ := K.original_point
  let A := K.ring
  let : Algebra R A := K.groundAlgebra
  obtain ⟨f, hf, ⟨e⟩⟩ := K.groundedLine.exists_principalModuleFrameAt z
  let T := Localization.Away f
  let : Algebra R T := inferInstance
  let : IsScalarTower R A T := inferInstance
  let k := Spec.map (CommRingCat.ofHom (algebraMap A T))
  let : IsOpenImmersion K.toOriginal := K.toOriginal_isOpenImmersion
  let j := k ≫ K.toOriginal
  have hComp : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
    rw [Category.assoc, K.toOriginal_ground, ← Spec.map_comp, IsScalarTower.algebraMap_eq R A T]
    rfl
  have hExists : z ∈ Set.range k := by
    change z ∈ Set.range (PrimeSpectrum.comap (algebraMap A T))
    rw [PrimeSpectrum.localization_away_comap_range T f]
    exact hf
  obtain ⟨t, ht⟩ := hExists
  refine ⟨{
    ring := CommRingCat.of T
    ground := inferInstance
    toOriginal := j
    openImmersion := inferInstance
    point := ⟨t, ?_⟩
    projection_eq := hComp
    line := K.groundedLine.affineRestriction (T := T)
    frame := K.groundedLine.principalAffineRestrictionFrame f e }⟩
  exact (congrArg K.toOriginal ht).trans hz

/-- The same original diagram over a locally Noetherian base. -/
theorem exists_actualRelativeCanonicalModuleFrame
    [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hNodal : ∀ (K : Type) [Field K] (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)),
      AtWorstNodal (pullback.snd p f)) (x : X) :
    Nonempty (ActualRelativeCanonicalModuleFrame p x) :=
  exists_actualRelativeCanonicalModuleFrame_arbitraryBase p hNodal x

end WP.AlgebraicGeometry.MarkedCurves
