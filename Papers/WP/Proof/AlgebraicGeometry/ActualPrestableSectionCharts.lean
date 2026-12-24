import Papers.WP.Proof.AlgebraicGeometry.StableMarkedChartDimension

/-! The smooth-mark charts and their dimension before imposing stability. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open WP.Geometry.SectionConormal WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog
section Mark
variable {S : Scheme.{0}} {g n : ℕ}

/-- Every mark is closed in its actual proper prestable family. -/
theorem prestableMarked_section_isClosedImmersion (F : PointedPrestableFamily S g n) (j : Fin n) :
    IsClosedImmersion (F.marks j) := by
  let := F.proper
  let : IsClosedImmersion (F.marks j ≫ F.projection) := by
    rw [F.section_eq]
    infer_instance
  exact IsClosedImmersion.of_comp (F.marks j) (F.projection)

end Mark

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
variable (ε : A →ₐ[R] R) {g n : ℕ}
variable (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n) (j : Fin n)
variable (u : Spec (CommRingCat.of A) ⟶ F.curve) [IsOpenImmersion u]

/-- The relative dimension of a nonempty standard smooth affine chart
containing the original section is determined by its actual connected curve fibre. -/
theorem prestableMarkedAffineChart_relativeDimension_eq_one {d : ℕ}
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
    have := prestableMarked_section_isClosedImmersion G j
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
open TopologicalSpace

/-- The original prestable mark in a standard smooth affine open of its curve
over an affine neighbourhood of a prescribed base point. -/
structure PrestableMarkedAffineSectionChart {S : Scheme.{0}} {g n : ℕ}
    (F : PointedPrestableFamily S g n) (k : Fin n) (x : S) where
  baseOpen : S.Opens
  baseAffine : IsAffineOpen baseOpen
  point_mem : x ∈ baseOpen
  ring : CommRingCat.{0}
  ground : Γ(S, baseOpen) ⟶ ring
  sectionRing : ring ⟶ Γ(S, baseOpen)
  sectionRing_ground : ground ≫ sectionRing = 𝟙 _
  standardSmooth : ground.hom.IsStandardSmooth
  intoCurve : Spec ring ⟶ F.curve
  [open_intoCurve : IsOpenImmersion intoCurve]
  intoCurve_ground : intoCurve ≫ F.projection = Spec.map ground ≫ baseAffine.fromSpec
  intoCurve_mark : Spec.map sectionRing ≫ intoCurve = baseAffine.fromSpec ≫ F.marks k

set_option maxHeartbeats 750000 in
-- The section chart uses two refinements and a change to a standard smooth algebra.
/-- Every base point has an explicit actual affine section chart. -/
theorem prestableMarkedAffineSectionChart_exists {S : Scheme.{0}} {g n : ℕ}
    (F : PointedPrestableFamily S g n) (k : Fin n) (x : S) :
    Nonempty (PrestableMarkedAffineSectionChart F k x) := by
  let p := F.projection
  let s := F.marks k
  let N := F.smoothMarks k
  let q := N.j ≫ p
  have hq : Smooth q := N.smooth
  have hNx : q (N.sectionLift x) = x := by
    have h := congrArg (fun m : S ⟶ S => m x) (show N.sectionLift ≫ q = 𝟙 S from by
      rw [← Category.assoc, N.factor]
      exact F.section_eq k)
    exact h
  obtain ⟨U, hU, V, hV, hxV, hVU, hstd⟩ :=
    (Smooth.iff_forall_exists_isStandardSmooth q).mp hq (N.sectionLift x)
  have hxU : x ∈ U := by
    have h := hVU hxV
    change q (N.sectionLift x) ∈ U at h
    rwa [hNx] at h
  let O : S.Opens := U ⊓ (N.sectionLift ⁻¹ᵁ V)
  have hxO : x ∈ O := ⟨hxU, hxV⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWO⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hxO O.2
  have hWU : W ≤ U := hWO.trans inf_le_left
  let R := Γ(S, U)
  let T := Γ(S, W)
  let A := Γ(N.U, V)
  let φ := q.appLE U V hVU
  let ρ := S.presheaf.map (homOfLE hWU).op
  let : Algebra R A := φ.hom.toAlgebra
  let : Algebra R T := ρ.hom.toAlgebra
  have hA : Algebra.IsStandardSmooth R A := hstd
  let B := T ⊗[R] A
  have hB : Algebra.IsStandardSmooth T B := inferInstance
  let f : Spec T ⟶ S := hW.fromSpec
  let u : Spec A ⟶ F.curve := hV.fromSpec ≫ N.j
  have hu : IsOpenImmersion u := by
    have := N.open_j
    dsimp only [u]
    infer_instance
  have hf : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion hW.fromSpec)
  let α : Spec (CommRingCat.of B) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[R] B).toRingHom)
  let β : Spec (CommRingCat.of B) ⟶ Spec T :=
    Spec.map (CommRingCat.ofHom (algebraMap T B))
  have hPb : IsPullback α β (Spec.map φ) (Spec.map ρ) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R T A)).flip
  have hφ : Spec.map φ ≫ hU.fromSpec = u ≫ p := by
    rw [IsAffineOpen.SpecMap_appLE_fromSpec]
    exact (Category.assoc _ _ _).symm
  have hρ : Spec.map ρ ≫ hU.fromSpec = f := hU.map_fromSpec hW _
  have hcomm : (α ≫ u) ≫ p = β ≫ f := by
    rw [Category.assoc, ← hφ, ← Category.assoc, hPb.w, Category.assoc, hρ]
  let v : Spec (CommRingCat.of B) ⟶ pullback p f := pullback.lift (α ≫ u) β hcomm
  have hv₁ : v ≫ pullback.fst p f = α ≫ u := pullback.lift_fst _ _ _
  have hv₂ : v ≫ pullback.snd p f = β := pullback.lift_snd _ _ _
  have hv : IsOpenImmersion v := by
    have hbig : IsPullback α β (u ≫ p) f := by
      rw [← hφ, ← hρ]
      have hpost : IsPullback (Spec.map ρ) (𝟙 (Spec T)) hU.fromSpec
          (Spec.map ρ ≫ hU.fromSpec) :=
        IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
      simpa only [Category.comp_id] using hPb.paste_vert hpost
    have hcart : IsPullback α v u (pullback.fst p f) :=
      IsPullback.of_bot (hv₂.symm ▸ hbig) hv₁.symm (IsPullback.of_hasPullback p f)
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hcart hu
  have hrange : Set.range (f ≫ s) ⊆ Set.range u := by
    rintro _ ⟨z, rfl⟩
    have hz : f z ∈ (W : Set S) :=
      hW.range_fromSpec ▸ (show f z ∈ Set.range f from ⟨z, rfl⟩)
    have hsV : N.sectionLift (f z) ∈ (V : Set _) := (hWO hz).2
    obtain ⟨w, hw⟩ := hV.range_fromSpec.symm ▸ hsV
    refine ⟨w, ?_⟩
    change N.j (hV.fromSpec w) = s (f z)
    rw [hw]
    exact congrArg (fun m : S ⟶ F.curve => m (f z)) N.factor
  let t₀ : Spec T ⟶ Spec A := IsOpenImmersion.lift u (f ≫ s) hrange
  have ht₀ : t₀ ≫ u = f ≫ s := IsOpenImmersion.lift_fac _ _ _
  have ht₀b : t₀ ≫ Spec.map φ = Spec.map ρ := by
    apply (cancel_mono hU.fromSpec).mp
    rw [Category.assoc, hφ, ← Category.assoc, ht₀, Category.assoc, hρ]
    simp [s, p, F.section_eq]
  let t : Spec T ⟶ Spec (CommRingCat.of B) :=
    hPb.lift t₀ (𝟙 _) (ht₀b.trans (Category.id_comp _).symm)
  have ht₁ : t ≫ α = t₀ := hPb.lift_fst _ _ _
  have ht₂ : t ≫ β = 𝟙 _ := hPb.lift_snd _ _ _
  let G := cartesianPrestableFamily F f
  have hsec : t ≫ v = G.marks k := by
    apply pullback.hom_ext
    · rw [Category.assoc, hv₁, ← Category.assoc, ht₁, ht₀]
      exact (cartesianMarks_fst p f F.marks F.section_eq k).symm
    · rw [Category.assoc, hv₂, ht₂]
      exact (G.section_eq k).symm
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective t
  have hψb : CommRingCat.ofHom (algebraMap T B) ≫ ψ = 𝟙 T := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id T, hψ]
    exact ht₂
  refine ⟨{
    baseOpen := W
    baseAffine := hW
    point_mem := hxW
    ring := CommRingCat.of B
    ground := CommRingCat.ofHom (algebraMap T B)
    sectionRing := ψ
    sectionRing_ground := hψb
    standardSmooth := RingHom.isStandardSmooth_algebraMap.mpr hB
    intoCurve := v ≫ pullback.fst p f
    open_intoCurve := inferInstance
    intoCurve_ground := ?_
    intoCurve_mark := ?_ }⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hv₂]
  · rw [hψ, ← Category.assoc, hsec]
    exact cartesianMarks_fst p f F.marks F.section_eq k

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
