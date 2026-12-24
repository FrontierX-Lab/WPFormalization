import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangentCharts
import Papers.WP.Proof.AlgebraicGeometry.SmoothMarkedFibreDimension

/-! A standard smooth chart containing an actual stable mark has relative dimension one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
variable (ε : A →ₐ[R] R) {g n : ℕ}
variable (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (j : Fin n)
variable (u : Spec (CommRingCat.of A) ⟶ F.prestable.curve) [IsOpenImmersion u]

/-- The relative dimension of a nonempty standard smooth affine chart
containing the original section is determined by its actual connected curve fibre. -/
theorem stableMarkedAffineChart_relativeDimension_eq_one {d : ℕ}
    [Algebra.IsStandardSmoothOfRelativeDimension d R A] (x : PrimeSpectrum R)
    (hp : u ≫ F.prestable.projection = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hs : Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ u = F.prestable.marks j) :
    d = 1 := by
  let K := x.asIdeal.ResidueField
  let B := K ⊗[R] A
  let p := F.prestable.projection
  let y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R K))
  let σ := Spec.map (CommRingCat.ofHom ε.toRingHom)
  let α : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : A →ₐ[R] B).toRingHom)
  let β : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K B))
  have hP : IsPullback α β (u ≫ p) y := by
    rw [hp]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct R K A)).flip
  let Y := pullback p y
  let v : Spec (CommRingCat.of B) ⟶ Y :=
    pullback.lift (α ≫ u) β (by rw [Category.assoc]; exact hP.w)
  have hv₁ : v ≫ pullback.fst p y = α ≫ u := pullback.lift_fst _ _ _
  have hv₂ : v ≫ pullback.snd p y = β := pullback.lift_snd _ _ _
  have hOpen : IsOpenImmersion v := by
    have hv : IsPullback α v u (pullback.fst p y) :=
      IsPullback.of_bot (hv₂.symm ▸ hP) hv₁.symm (IsPullback.of_hasPullback p y)
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hv inferInstance
  let η := baseChangedAugmentation (T := K) ε
  let t := Spec.map (CommRingCat.ofHom η.toRingHom)
  have ht₁ : t ≫ α = y ≫ σ := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext z
    change η ((1 : K) ⊗ₜ[R] z) = algebraMap R K (ε z)
    simp [η, Algebra.smul_def]
  have ht₂ : t ≫ β = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact η.commutes z
  let G := cartesianStableFamily F y
  let s := G.prestable.marks j
  have htv : t ≫ v = s := by
    apply pullback.hom_ext
    · change (t ≫ v) ≫ pullback.fst p y = _
      rw [Category.assoc, hv₁, ← Category.assoc, ht₁, Category.assoc, hs]
      exact (cartesianMarks_fst p y F.prestable.marks F.prestable.section_eq j).symm
    · change (t ≫ v) ≫ pullback.snd p y = _
      rw [Category.assoc, hv₂, ht₂]
      exact (G.prestable.section_eq j).symm
  have hclosed : IsClosed ({v (t (IsLocalRing.closedPoint K))} : Set Y) := by
    have := stableMarked_section_isClosedImmersion G j
    have hc := s.isClosedEmbedding.isClosed_range
    have he : Set.range s = {v (t (IsLocalRing.closedPoint K))} := by
      rw [← htv]
      ext z
      simp only [Scheme.Hom.comp_apply, Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl⟩
        exact congrArg (fun z => v (t z)) (Subsingleton.elim a (IsLocalRing.closedPoint K))
      · rintro rfl
        exact ⟨IsLocalRing.closedPoint K, rfl⟩
    exact he ▸ hc
  have hconnected : ConnectedSpace Y :=
    F.prestable.connected.geometrically_connectedSpace _ _ _ (IsPullback.of_hasPullback p y)
  have hd : topologicalKrullDim Y = 1 := (F.prestable.geometricFibres K y).dimension
  have hB : ringKrullDim B ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact v.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hd.le
  have hle := affineMarkedFibre_relativeDimension_le_one (n := d) η hB
  have hne : d ≠ 0 := by
    intro h
    subst d
    exact nonDiscrete_openMarkedCurve v.isOpenEmbedding (t (IsLocalRing.closedPoint K)) hclosed hd
      (affineSmoothFibre_discrete_of_relativeDimension_zero (K := K) (B := B))
  omega

/-- The actual stable marked conormal is a trivial line in a nonempty
standard smooth affine chart through its section. -/
theorem stableMarkedCotangent_standardSmoothChart_trivialization
    [Nontrivial R] [Algebra.IsStandardSmooth R A]
    (hp : u ≫ F.prestable.projection = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hs : Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ u = F.prestable.marks j) :
    Nonempty (markedCotangent F j ≅ unit (Spec (CommRingCat.of R))) := by
  obtain ⟨x⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr (inferInstance : Nontrivial R)
  obtain ⟨_, _, _, _, ⟨P⟩⟩ := Algebra.IsStandardSmooth.out (R := R) (S := A)
  have h : Algebra.IsStandardSmoothOfRelativeDimension P.dimension R A :=
    P.isStandardSmoothOfRelativeDimension rfl
  have hP := stableMarkedAffineChart_relativeDimension_eq_one (d := P.dimension) ε F j u x hp hs
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 R A := hP ▸ h
  have hA : Nontrivial A := ε.toRingHom.domain_nontrivial
  exact stableMarkedCotangent_affineChart_trivialization ε F j u hs

end WP.AlgebraicGeometry.MarkedCurves
