import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothRelativeDimensionEquality
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalSmoothMark

/-! A genuine smooth rank-one fibre chart determines relative dimension
one on an original smooth neighbourhood of its image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A standard-smooth chart along the original affine-base smooth locus
retains a single relative dimension over its full original ground. -/
private theorem exists_actualSmoothAffineRelativeDimension {R : CommRingCat.{0}}
    {X : Scheme.{0}} (g : X ⟶ Spec R) [Smooth g] (y : X) :
    ∃ (A : CommRingCat.{0}) (j : Spec A ⟶ X) (z : Spec A) (d : ℕ),
      j z = y ∧ IsOpenImmersion j ∧ SmoothOfRelativeDimension d (j ≫ g) := by
  obtain ⟨A, j, hj, z, hz⟩ := Scheme.exists_Spec_apply_eq y
  let : IsOpenImmersion j := hj
  let f := Spec.preimage (j ≫ g)
  let : Algebra R A := f.hom.toAlgebra
  have hf : Spec.map f = j ≫ g := Spec.map_preimage _
  have hSmooth : Smooth (Spec.map f) := hf.symm ▸ inferInstanceAs (Smooth (j ≫ g))
  have hRing : (algebraMap R A).Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp hSmooth
  obtain ⟨S, hS, hStd⟩ := RingHom.smooth_iff_locally_isStandardSmooth.mp hRing
  have hPoint : ∃ s ∈ S, s ∉ z.asIdeal := by
    by_contra! hn
    exact z.isPrime.ne_top (top_unique (hS ▸ Ideal.span_le.mpr hn))
  obtain ⟨s, hs, hsz⟩ := hPoint
  let B := Localization.Away s
  let i := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let : IsOpenImmersion i := IsOpenImmersion.of_isLocalization s
  have hRange : z ∈ Set.range i := by
    change z ∈ Set.range (PrimeSpectrum.comap (algebraMap A B))
    rw [PrimeSpectrum.localization_away_comap_range B s]
    exact hsz
  obtain ⟨w, hw⟩ := hRange
  let : Algebra.IsStandardSmooth R B := RingHom.isStandardSmooth_algebraMap.mp (by
    rw [IsScalarTower.algebraMap_eq R A B]
    exact hStd s hs)
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := R) (S := B)
  let d := P.dimension
  have hStdD : Algebra.IsStandardSmoothOfRelativeDimension d R B :=
    P.isStandardSmoothOfRelativeDimension rfl
  have hDim : SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)).mpr
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := d)).mpr hStdD)
  have hComp : (i ≫ j) ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [Category.assoc, ← hf]
    change Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) = _
    rw [← Spec.map_comp]
    rfl
  refine ⟨CommRingCat.of B, i ≫ j, w, d, ?_, inferInstance, hComp.symm ▸ hDim⟩
  rw [Scheme.Hom.comp_apply, hw]
  exact hz

/-- The same original smooth chart has relative dimension one if it meets
the genuine relative-one smooth open of an actual field fibre. -/
theorem actualSmoothRelativeDimensionOne_neighbourhood_of_fibre {R : CommRingCat.{0}}
    {X : Scheme.{0}} {K : Type} [Field K] (g : X ⟶ Spec R) [LocallyOfFinitePresentation g]
    (i : Spec (CommRingCat.of K) ⟶ Spec R) (y : X) (y₀ : ↥(pullback i g))
    (hy : pullback.snd i g y₀ = y) (hSmooth : y ∈ g.smoothLocus)
    (hFibre : SmoothAt (pullback.fst i g) y₀) :
    ∃ (A : CommRingCat.{0}) (j : Spec A ⟶ X) (z : Spec A),
      j z = y ∧ IsOpenImmersion j ∧ SmoothOfRelativeDimension 1 (j ≫ g) := by
  let W := g.smoothLocus
  let v := W.ι
  let w : W := ⟨y, hSmooth⟩
  let : Smooth (v ≫ g) := smoothLocus_openRestriction_smooth g
  obtain ⟨A, j, z, d, hz, hj, hd⟩ := exists_actualSmoothAffineRelativeDimension (v ≫ g) w
  let : IsOpenImmersion j := hj
  let j' := j ≫ v
  have hyj : j' z = y := congrArg v hz
  have hd' : SmoothOfRelativeDimension d (j' ≫ g) := by
    rw [Category.assoc]
    exact hd
  let a := pullback.fst j' (pullback.snd i g)
  let b := pullback.snd j' (pullback.snd i g)
  let q := pullback.fst i g
  let : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (pullback.snd j' (pullback.snd i g)))
  obtain ⟨z₀, _, hz₀⟩ := Scheme.Pullback.exists_preimage_pullback (f := j')
    (g := pullback.snd i g) z y₀ (hyj.trans hy.symm)
  have hP : IsPullback a (b ≫ q) (j' ≫ g) i :=
    (IsPullback.of_hasPullback j' (pullback.snd i g)).paste_vert
      (IsPullback.of_hasPullback i g).flip
  have hbd : SmoothOfRelativeDimension d (b ≫ q) := MorphismProperty.of_isPullback hP hd'
  obtain ⟨U, u, hu, t, ht, hU⟩ := hFibre
  let : IsOpenImmersion u := hu
  obtain ⟨x, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := b) (g := u)
    z₀ t (hz₀.trans ht.symm)
  let l := pullback.fst b u
  let r := pullback.snd b u
  let q' := l ≫ b ≫ q
  have hq' : q' = r ≫ u ≫ q := by
    change l ≫ b ≫ q = r ≫ u ≫ q
    rw [← Category.assoc, ← Category.assoc, pullback.condition]
  let : SmoothOfRelativeDimension d q' :=
    HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension d) l (b ≫ q) hbd
  let : SmoothOfRelativeDimension 1 q' := hq'.symm ▸
    HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1) r (u ≫ q) hU
  have hD := actualSmoothRelativeDimension_eq_of_point q' x d 1
  exact ⟨A, j', z, hyj, inferInstance, hD ▸ hd'⟩

end WP.AlgebraicGeometry.MarkedCurves
