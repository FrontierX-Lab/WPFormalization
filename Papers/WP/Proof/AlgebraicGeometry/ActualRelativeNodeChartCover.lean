import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeSchemeClosedFibreChart
import Papers.WP.Proof.AlgebraicGeometry.ActualProperBasePointwiseCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSmoothFromFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothRelativeDimensionFromFibre

/-! Actual standard relative nodal charts and unchanged smooth charts
cover the total scheme of the original proper nodal family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1700000 in
-- The actual relative chart uses dependent affine and scalar data.
private theorem smooth_of_actualQuotientClosedFibre {R : CommRingCat.{0}} {X : Scheme.{0}}
    (g : X ⟶ Spec R) [Flat g] [LocallyOfFinitePresentation g] (z : X)
    (hm : (g z).asIdeal.IsMaximal) :
    let m := (g z).asIdeal
    let K := R ⧸ m
    letI : m.IsMaximal := hm
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    ∀ x : ↥(pullback i g), pullback.snd i g x = z →
      SmoothAt (pullback.fst i g) x → z ∈ g.smoothLocus := by
  intro m K i x hx hSmooth
  let : m.IsMaximal := hm
  let : Field K := Ideal.Quotient.field m
  let y := g z
  let r := (Spec R).fromSpecResidueField y
  let eK : K ≃ₐ[K] m.ResidueField := AlgEquiv.ofBijective (Algebra.ofId K m.ResidueField)
    m.bijective_algebraMap_quotient_residueField
  let e := eK.toRingEquiv.toCommRingCatIso ≪≫ (Scheme.Spec.residueFieldIso R y).symm
  let k := Spec.map e.hom
  let : IsIso k := inferInstanceAs (IsIso (Spec.map e.hom))
  have hk : k ≫ i = r := by
    change Spec.map (eK.toRingEquiv.toCommRingCatIso.hom ≫ (Scheme.Spec.residueFieldIso R
      y).inv) ≫ i = _
    rw [Spec.map_comp, Category.assoc, ← Spec.map_comp]
    have hRing : CommRingCat.ofHom (Ideal.Quotient.mk m) ≫ eK.toRingEquiv.toCommRingCatIso.hom =
        CommRingCat.ofHom (algebraMap R m.ResidueField) := by
      change CommRingCat.ofHom (algebraMap R K) ≫ CommRingCat.ofHom (algebraMap K
        m.ResidueField) = _
      exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R K m.ResidueField).symm
    rw [hRing]
    exact Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField R y
  let b := pullback.map r g i g k (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using hk.symm) (by simp)
  let φ : g.fiber y ≅ pullback i g := pullbackSymmetry g r ≪≫ asIso b
  let q := g.fiberToSpecResidueField y
  let : LocallyOfFinitePresentation q := MorphismProperty.pullback_snd g r inferInstance
  let w := g.asFiber z
  have hφ : φ.hom ≫ pullback.fst i g = q ≫ k := by
    change (pullbackSymmetry g r).hom ≫ b ≫ pullback.fst i g = _
    rw [show b ≫ pullback.fst i g = pullback.fst r g ≫ k from pullback.lift_fst _ _ _,
      ← Category.assoc, pullbackSymmetry_hom_comp_fst]
    rfl
  have hφ' : φ.hom ≫ pullback.snd i g = g.fiberι y := by
    change (pullbackSymmetry g r).hom ≫ b ≫ pullback.snd i g = _
    rw [show b ≫ pullback.snd i g = pullback.snd r g ≫ 𝟙 _ from pullback.lift_snd _ _ _,
      Category.comp_id, pullbackSymmetry_hom_comp_snd]
    rfl
  let : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let : IsClosedImmersion (pullback.snd i g) := inferInstance
  have hx' : φ.hom w = x := by
    apply (IsClosedImmersion.isClosedEmbedding (pullback.snd i g)).injective
    change (φ.hom ≫ pullback.snd i g) w = _
    rw [hφ', g.fiberι_asFiber z, hx]
  obtain ⟨U, u, hu, t, ht, hSmoothU⟩ := hSmooth
  let : IsOpenImmersion u := hu
  let : SmoothOfRelativeDimension 1 (u ≫ pullback.fst i g) := hSmoothU
  let : Smooth (u ≫ pullback.fst i g) := SmoothOfRelativeDimension.smooth 1 _
  have hK : x ∈ (pullback.fst i g).smoothLocus := by
    rw [← ht, ← Scheme.Hom.mem_preimage, Scheme.Hom.preimage_smoothLocus_eq,
      Scheme.Hom.smoothLocus_eq_top]
    trivial
  have hκ : w ∈ (φ.hom ≫ pullback.fst i g).smoothLocus := by
    rw [← Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.mem_preimage, hx']
    exact hK
  have hd : (q.stalkMap w).hom.FormallySmooth := by
    rw [Scheme.Hom.mem_smoothLocus, hφ, Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp] at hκ
    exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso (k.stalkMap (q w)) _).mp hκ
  exact mem_smoothLocus_of_mem_residue_fibre_smoothLocus g z hd

/-- A relative standard nodal chart retains its actual étale coefficient
base, both maps, and the composite ground equality on the same family. -/
structure ActualRelativeStandardNodeChart {X S Z : Scheme.{0}} (p : X ⟶ S) (j : Z ⟶ X) where
  coeff : Type
  [coeffRing : CommRing coeff]
  smoothing : coeff
  v : Spec (CommRingCat.of coeff) ⟶ S
  [vEtale : Etale v]
  n : Z ⟶ Spec (CommRingCat.of (NodeTensor.CoordinateRing coeff smoothing))
  [nEtale : Etale n]
  projection_eq : j ≫ p = n ≫ relativeAffineNodeProjection smoothing ≫ v

set_option maxHeartbeats 1700000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The literal original proper nodal family is covered by actual smooth
charts and common relative standard node charts. -/
theorem actualRelativeStandardNodeChart_cover_openRelativeOne_arbitraryBase {X S : Scheme.{0}}
    (p : X ⟶ S) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hNodal : ∀ (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ S), AtWorstNodal
      (pullback.snd p t))
    (x : X) : ∃ (Z : Scheme.{0}) (j : Z ⟶ X) (z : Z), j z = x ∧ Etale j ∧
      ((IsOpenImmersion j ∧ SmoothOfRelativeDimension 1 (j ≫ p)) ∨
        Nonempty (ActualRelativeStandardNodeChart p j)) := by
  let P {Z : Scheme.{0}} (j : Z ⟶ X) := Etale j ∧
    ((IsOpenImmersion j ∧ SmoothOfRelativeDimension 1 (j ≫ p)) ∨ Nonempty
      (ActualRelativeStandardNodeChart p j))
  obtain ⟨Z, j, z, hz, _, hj⟩ := actualPointwiseFlatSourceChartMaps_of_closedAffineBase p P (by
    intro R v _ y hm
    let g := pullback.snd p v
    let f := pullback.fst p v
    let m := (g y).asIdeal
    let : m.IsMaximal := hm
    let K := R ⧸ m
    let : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    let t : Spec (CommRingCat.of K) := ⟨⊥, inferInstance⟩
    have hi : i t = g y := by
      apply PrimeSpectrum.ext
      change (⊥ : Ideal K).comap (Ideal.Quotient.mk m) = m
      rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    obtain ⟨y₀, _, hy₀⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := g) t y hi
    let ε := pullbackSymmetry i g ≪≫ iteratedPullbackIso p v i
    have hε : ε.hom ≫ pullback.snd p (i ≫ v) = pullback.fst i g := by
      rw [Iso.trans_hom, Category.assoc, iteratedPullbackIso_snd, pullbackSymmetry_hom_comp_snd]
    have hε' : ε.inv ≫ pullback.fst i g = pullback.snd p (i ≫ v) := by
      rw [← hε, Iso.inv_hom_id_assoc]
    have hFib := atWorstNodal_transport ε.symm _ hε' (hNodal K (i ≫ v))
    rcases hFib y₀ with hSmooth | hNode
    · have hSmoothY := smooth_of_actualQuotientClosedFibre g y hm y₀ hy₀ hSmooth
      obtain ⟨A, k, z, hz, hk, hDim⟩ :=
        actualSmoothRelativeDimensionOne_neighbourhood_of_fibre g i y y₀ hy₀ hSmoothY hSmooth
      let : IsOpenImmersion k := hk
      let : SmoothOfRelativeDimension 1 (k ≫ g) := hDim
      let j := k ≫ f
      have hJ : j ≫ p = (k ≫ g) ≫ v := by
        change (k ≫ f) ≫ p = _
        rw [Category.assoc, pullback.condition, Category.assoc]
      have hj : SmoothOfRelativeDimension 1 (j ≫ p) := by
        rw [hJ]
        exact inferInstanceAs (SmoothOfRelativeDimension (1 + 0) ((k ≫ g) ≫ v))
      exact ⟨Spec A, j, z, congrArg f hz, inferInstance, inferInstance, Or.inl ⟨inferInstance, hj⟩⟩
    · obtain ⟨C, _, _, a, Q, q, l, n, hC, hL, hN, hPoint, hOver⟩ :=
        relativeNodeOriginalEtaleChart_of_schemeClosedFibre_arbitraryBase g m y₀
          (Classical.choice hNode)
      let : Etale (Spec.map (CommRingCat.ofHom (algebraMap R C))) := hC
      let : Etale l := hL
      let j := l ≫ f
      refine ⟨Q, j, q, ?_, inferInstance, inferInstance, Or.inr ⟨{
        coeff := C
        smoothing := a
        v := Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ v
        n := n
        nEtale := hN
        projection_eq := ?_ }⟩⟩
      · change f (l q) = f y
        rw [hPoint, hy₀]
      · change (l ≫ f) ≫ p = _
        rw [Category.assoc, pullback.condition, ← Category.assoc l, hOver, Category.assoc,
          Category.assoc]) x
  exact ⟨Z, j, z, hz, hj⟩

set_option maxHeartbeats 1700000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The same original diagram over a locally Noetherian base. -/
theorem actualRelativeStandardNodeChart_cover_openRelativeOne {X S : Scheme.{0}}
  [IsLocallyNoetherian S]
    (p : X ⟶ S) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hNodal : ∀ (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ S), AtWorstNodal
      (pullback.snd p t))
    (x : X) : ∃ (Z : Scheme.{0}) (j : Z ⟶ X) (z : Z), j z = x ∧ Etale j ∧
      ((IsOpenImmersion j ∧ SmoothOfRelativeDimension 1 (j ≫ p)) ∨ Nonempty
        (ActualRelativeStandardNodeChart p j)) :=
  actualRelativeStandardNodeChart_cover_openRelativeOne_arbitraryBase p hNodal x

set_option maxHeartbeats 1700000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The actual original chart cover without the additional open-immersion readout. -/
theorem actualRelativeStandardNodeChart_cover_relativeOne {X S : Scheme.{0}} [IsLocallyNoetherian S]
    (p : X ⟶ S) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hNodal : ∀ (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ S), AtWorstNodal
      (pullback.snd p t))
    (x : X) : ∃ (Z : Scheme.{0}) (j : Z ⟶ X) (z : Z), j z = x ∧ Etale j ∧
      (SmoothOfRelativeDimension 1 (j ≫ p) ∨ Nonempty (ActualRelativeStandardNodeChart p j)) := by
  obtain ⟨Z, j, z, hz, hj, hCover⟩ := actualRelativeStandardNodeChart_cover_openRelativeOne p
    hNodal x
  exact ⟨Z, j, z, hz, hj, hCover.imp And.right id⟩

set_option maxHeartbeats 1700000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The original family is covered by smooth and standard relative node charts. -/
theorem actualRelativeStandardNodeChart_cover {X S : Scheme.{0}} [IsLocallyNoetherian S]
    (p : X ⟶ S) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hNodal : ∀ (K : Type) [Field K] (t : Spec (CommRingCat.of K) ⟶ S), AtWorstNodal
      (pullback.snd p t))
    (x : X) : ∃ (Z : Scheme.{0}) (j : Z ⟶ X) (z : Z), j z = x ∧ Etale j ∧
      (Smooth (j ≫ p) ∨ Nonempty (ActualRelativeStandardNodeChart p j)) := by
  obtain ⟨Z, j, z, hz, hj, hCover⟩ := actualRelativeStandardNodeChart_cover_relativeOne p hNodal x
  refine ⟨Z, j, z, hz, hj, hCover.imp ?_ id⟩
  intro h
  let : SmoothOfRelativeDimension 1 (j ≫ p) := h
  exact SmoothOfRelativeDimension.smooth 1 _

end WP.AlgebraicGeometry.MarkedCurves
