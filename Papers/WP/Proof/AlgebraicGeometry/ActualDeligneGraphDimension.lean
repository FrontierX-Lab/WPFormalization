import Papers.WP.Proof.AlgebraicGeometry.StableMarkedChartDimension

/-! The fibre dimension argument uses only prestability. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph

variable {S T : Scheme.{0}} {g n : ℕ}

/-- Every mark is closed in its actual proper prestable family. -/
theorem mark_closed (F : PointedPrestableFamily S g n) (j : Fin n) :
    IsClosedImmersion (F.marks j) := by
  let := F.proper
  let : IsClosedImmersion (F.marks j ≫ F.projection) := by
    rw [F.section_eq]
    infer_instance
  exact IsClosedImmersion.of_comp (F.marks j) (F.projection)

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
variable (ε : A →ₐ[R] R) {g n : ℕ}
variable (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n) (j : Fin n)
variable (u : Spec (CommRingCat.of A) ⟶ F.curve) [IsOpenImmersion u]

/-- The relative dimension of a nonempty standard smooth affine chart
containing the original section is determined by its actual connected curve fibre. -/
theorem dimension_one {d : ℕ}
    [Algebra.IsStandardSmoothOfRelativeDimension d R A] (x : PrimeSpectrum R)
    (hp : u ≫ F.projection = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hs : Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ u = F.marks j) :
    d = 1 := by
  let K := x.asIdeal.ResidueField
  let B := K ⊗[R] A
  let p := F.projection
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
  let G := cartesianPrestableFamily F y
  let s := G.marks j
  have htv : t ≫ v = s := by
    apply pullback.hom_ext
    · change (t ≫ v) ≫ pullback.fst p y = _
      rw [Category.assoc, hv₁, ← Category.assoc, ht₁, Category.assoc, hs]
      exact (cartesianMarks_fst p y F.marks F.section_eq j).symm
    · change (t ≫ v) ≫ pullback.snd p y = _
      rw [Category.assoc, hv₂, ht₂]
      exact (G.section_eq j).symm
  have hclosed : IsClosed ({v (t (IsLocalRing.closedPoint K))} : Set Y) := by
    have := mark_closed G j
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
    F.connected.geometrically_connectedSpace _ _ _ (IsPullback.of_hasPullback p y)
  have hd : topologicalKrullDim Y = 1 := (F.geometricFibres K y).dimension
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

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph
