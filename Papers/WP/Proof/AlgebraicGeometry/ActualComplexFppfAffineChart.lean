import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Papers.WP.Proof.AlgebraicGeometry.ActualSpecAlgebraPointsNaturality
import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! Principal shrinking of a genuinely flat finitely presented affine chart over a base point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

private abbrev v := Spec.algebraMap R S

/-- Given a point of the image of an actual flat locally finitely presented affine chart,
there is a principal neighbourhood on which its original base change is faithfully flat. -/
theorem exists_actualFppfPrincipalAffineRefinement
    [Flat (v R S)] [LocallyOfFinitePresentation (v R S)]
    (z : PrimeSpectrum R) (hz : z ∈ Set.range (v R S)) :
    ∃ f : R, f ∉ z.asIdeal ∧
      let T := Localization.Away f
      let B := T ⊗[R] S
      Module.FaithfullyFlat T B ∧ LocallyOfFinitePresentation (Spec.algebraMap T B) := by
  have hopen : IsOpen (Set.range (v R S) : Set (PrimeSpectrum R)) :=
    (v R S).isOpenMap.isOpen_range
  obtain ⟨_, ⟨f, rfl⟩, hzf, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hopen z hz
  let T := Localization.Away f
  let B := T ⊗[R] S
  let q := Spec.algebraMap T B
  let i := Spec.algebraMap R T
  let k := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight.toRingHom : S →+* B))
  have hp : IsPullback q k i (v R S) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R T S)
  have hq : Flat q := MorphismProperty.of_isPullback (P := @Flat) hp.flip inferInstance
  have hrange : Set.range i = (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range T f
  have hsurj : Surjective q := by
    refine ⟨fun x => ?_⟩
    have hx : i x ∈ Set.range (v R S) :=
      hsub ((Set.ext_iff.mp hrange (i x)).mp ⟨x, rfl⟩)
    obtain ⟨y, hy⟩ := hx
    obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    refine ⟨hp.isoPullback.inv w, ?_⟩
    rw [← Scheme.Hom.comp_apply, hp.isoPullback_inv_fst, hw]
  refine ⟨f, hzf, ?_, MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
    hp.flip inferInstance⟩
  exact RingHom.faithfullyFlat_algebraMap_iff.mp
    ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap T B))).mp ⟨hq, hsurj⟩)

end WP.AlgebraicGeometry

end

/-! One actual faithfully flat affine refinement through a prescribed base point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe w

namespace WP.AlgebraicGeometry

variable {S : Scheme.{0}} (p : S ⟶ Spec (CommRingCat.of ℂ))
    (C : S.Cover.{w} Scheme.fppfPrecoverage)

/-- The two affine bases and actual refinement maps selected from an fppf covering family. -/
structure ActualComplexFppfAffineChart (z : S) where
  R : Type
  B : Type
  [commR : CommRing R]
  [commB : CommRing B]
  [complexR : Algebra ℂ R]
  [scalar : Algebra R B]
  [ff : Module.FaithfullyFlat R B]
  [lfp : LocallyOfFinitePresentation (Spec.algebraMap R B)]
  base : Spec (CommRingCat.of R) ⟶ S
  isOpen : IsOpenImmersion base
  covers : z ∈ Set.range base
  member : C.I₀
  chart : Spec (CommRingCat.of B) ⟶ C.X member
  comm : chart ≫ C.f member = Spec.algebraMap R B ≫ base

attribute [instance] ActualComplexFppfAffineChart.commR ActualComplexFppfAffineChart.commB
  ActualComplexFppfAffineChart.complexR
  ActualComplexFppfAffineChart.scalar ActualComplexFppfAffineChart.ff
  ActualComplexFppfAffineChart.lfp

set_option maxHeartbeats 900000 in
-- Compare a member of the given cover and an actual affine open in its fibre product.
include p in
/-- Each point has a principal affine neighbourhood with a single affine faithfully flat
refinement factoring through one member of the originally given cover. -/
theorem exists_actualComplexFppfAffineChart (z : S) :
    Nonempty (ActualComplexFppfAffineChart C z) := by
  let U := S.affineOpenCover
  let i := U.idx z
  let R := U.X i
  let v := U.f i
  obtain ⟨x, hx⟩ := U.covers z
  have hC := (Scheme.presieve₀_mem_precoverage_iff
    (P := @Flat ⊓ @LocallyOfFinitePresentation) C.toPreZeroHypercover).mp C.mem₀
  obtain ⟨j, y, hy⟩ := hC.1 z
  have hxy : C.f j y = v x := hy.trans hx.symm
  obtain ⟨w, _, hw⟩ := Scheme.Pullback.exists_preimage_pullback y x hxy
  let t := pullback.fst (C.f j) v
  let r := pullback.snd (C.f j) v
  let V := (pullback (C.f j) v).affineOpenCover
  let l := V.idx w
  let B := V.X l
  let k := V.f l
  let : Algebra R B := (Spec.preimage (k ≫ r)).hom.toAlgebra
  let f := Spec.algebraMap R B
  have hf : f = k ≫ r := Spec.map_preimage _
  have hz : x ∈ Set.range f := by
    obtain ⟨b, hb⟩ := V.covers w
    refine ⟨b, ?_⟩
    rw [hf, Scheme.Hom.comp_apply]
    exact (congrArg (fun t => r t) hb).trans hw
  let : Flat (C.f j) := (hC.2 j).1
  let : LocallyOfFinitePresentation (C.f j) := (hC.2 j).2
  let : IsOpenImmersion k := V.map_prop l
  let : Flat f := by rw [hf]; infer_instance
  let : LocallyOfFinitePresentation f := by rw [hf]; infer_instance
  obtain ⟨s, hxs, hff, hl⟩ := exists_actualFppfPrincipalAffineRefinement R B x hz
  let T := Localization.Away s
  let W := T ⊗[R] B
  let b := Spec.algebraMap R T
  let u := Spec.algebraMap T W
  let m : B →ₐ[R] W := Algebra.TensorProduct.includeRight
  let a := Spec.map (CommRingCat.ofHom m.toRingHom)
  let : Algebra ℂ T := (Spec.preimage ((b ≫ v) ≫ p)).hom.toAlgebra
  let : Module.FaithfullyFlat T W := hff
  let : LocallyOfFinitePresentation u := hl
  let : IsOpenImmersion v := U.map_prop i
  let : IsOpenImmersion b := by
    change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R T)))
    infer_instance
  have hcov : z ∈ Set.range (b ≫ v) := by
    have hx' : x ∈ Set.range b := by
      change x ∈ Set.range (PrimeSpectrum.comap (algebraMap R T))
      rw [PrimeSpectrum.localization_away_comap_range T s]
      exact hxs
    obtain ⟨c, hc⟩ := hx'
    exact ⟨c, by rw [Scheme.Hom.comp_apply, hc]; exact hx⟩
  have hsq : a ≫ f = u ≫ b :=
    (actualSpecMap_algHom_over m).trans
      (actualSpecMap_algHom_over (IsScalarTower.toAlgHom R T W)).symm
  have hc : (a ≫ k ≫ t) ≫ C.f j = u ≫ b ≫ v := by
    have hr : t ≫ C.f j = r ≫ v := pullback.condition
    rw [Category.assoc, Category.assoc, hr, ← Category.assoc k, ← hf, ← Category.assoc, hsq,
      Category.assoc]
  exact ⟨{
    R := T
    B := W
    base := b ≫ v
    isOpen := inferInstance
    covers := hcov
    member := j
    chart := a ≫ k ≫ t
    comm := hc }⟩

end WP.AlgebraicGeometry

end
