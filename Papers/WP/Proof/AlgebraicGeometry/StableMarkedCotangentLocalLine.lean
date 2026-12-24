import Papers.WP.Proof.AlgebraicGeometry.StableMarkedChartDimension

/-! The cotangent line of each actual stable marked family is locally trivial over its base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The original stable mark in a standard smooth affine open of its curve
over an affine neighbourhood of a prescribed base point. -/
structure StableMarkedAffineSectionChart {S : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) (k : Fin n) (x : S) where
  baseOpen : S.Opens
  baseAffine : IsAffineOpen baseOpen
  point_mem : x ∈ baseOpen
  ring : CommRingCat.{0}
  ground : Γ(S, baseOpen) ⟶ ring
  sectionRing : ring ⟶ Γ(S, baseOpen)
  sectionRing_ground : ground ≫ sectionRing = 𝟙 _
  standardSmooth : ground.hom.IsStandardSmooth
  intoCurve : Spec ring ⟶ F.prestable.curve
  [open_intoCurve : IsOpenImmersion intoCurve]
  intoCurve_ground : intoCurve ≫ F.prestable.projection = Spec.map ground ≫ baseAffine.fromSpec
  intoCurve_mark : Spec.map sectionRing ≫ intoCurve = baseAffine.fromSpec ≫ F.prestable.marks k

/-- Every base point has an explicit actual affine section chart. -/
theorem stableMarkedAffineSectionChart_exists {S : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) (k : Fin n) (x : S) :
    Nonempty (StableMarkedAffineSectionChart F k x) := by
  let p := F.prestable.projection
  let s := F.prestable.marks k
  let N := F.prestable.smoothMarks k
  let q := N.j ≫ p
  have hq : Smooth q := N.smooth
  have hNx : q (N.sectionLift x) = x := by
    have h := congrArg (fun m : S ⟶ S => m x) (show N.sectionLift ≫ q = 𝟙 S from by
      rw [← Category.assoc, N.factor]
      exact F.prestable.section_eq k)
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
  let u : Spec A ⟶ F.prestable.curve := hV.fromSpec ≫ N.j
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
    exact congrArg (fun m : S ⟶ F.prestable.curve => m (f z)) N.factor
  let t₀ : Spec T ⟶ Spec A := IsOpenImmersion.lift u (f ≫ s) hrange
  have ht₀ : t₀ ≫ u = f ≫ s := IsOpenImmersion.lift_fac _ _ _
  have ht₀b : t₀ ≫ Spec.map φ = Spec.map ρ := by
    apply (cancel_mono hU.fromSpec).mp
    rw [Category.assoc, hφ, ← Category.assoc, ht₀, Category.assoc, hρ]
    simp [s, p, F.prestable.section_eq]
  let t : Spec T ⟶ Spec (CommRingCat.of B) :=
    hPb.lift t₀ (𝟙 _) (ht₀b.trans (Category.id_comp _).symm)
  have ht₁ : t ≫ α = t₀ := hPb.lift_fst _ _ _
  have ht₂ : t ≫ β = 𝟙 _ := hPb.lift_snd _ _ _
  let G := cartesianStableFamily F f
  have hsec : t ≫ v = G.prestable.marks k := by
    apply pullback.hom_ext
    · rw [Category.assoc, hv₁, ← Category.assoc, ht₁, ht₀]
      exact (cartesianMarks_fst p f F.prestable.marks F.prestable.section_eq k).symm
    · rw [Category.assoc, hv₂, ht₂]
      exact (G.prestable.section_eq k).symm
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
    exact cartesianMarks_fst p f F.prestable.marks F.prestable.section_eq k

/-- Every point of the original base has an affine open on which the
intrinsic cotangent of the original stable mark is a trivial line. -/
theorem stableMarkedCotangent_locallyTrivial {S : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) (k : Fin n) (x : S) :
    ∃ (W : S.Opens) (hW : IsAffineOpen W), x ∈ W ∧
      Nonempty ((Scheme.Modules.pullback hW.fromSpec).obj (markedCotangent F k) ≅
        unit (Spec Γ(S, W))) := by
  obtain ⟨C⟩ := stableMarkedAffineSectionChart_exists F k x
  let T := Γ(S, C.baseOpen)
  let f := C.baseAffine.fromSpec
  let p := F.prestable.projection
  let G := cartesianStableFamily F f
  let : Algebra T C.ring := C.ground.hom.toAlgebra
  have hstd : Algebra.IsStandardSmooth T C.ring := C.standardSmooth
  let a : C.ring →ₐ[T] T :=
    { __ := C.sectionRing.hom
      commutes' t := congrArg (fun m : T ⟶ T => m t) C.sectionRing_ground }
  let v : Spec C.ring ⟶ G.prestable.curve :=
    pullback.lift C.intoCurve (Spec.map C.ground) C.intoCurve_ground
  have hv₁ : v ≫ pullback.fst p f = C.intoCurve := pullback.lift_fst _ _ _
  have hv₂ : v ≫ pullback.snd p f = Spec.map C.ground := pullback.lift_snd _ _ _
  have ho : IsOpenImmersion v := by
    have : IsOpenImmersion (v ≫ pullback.fst p f) := hv₁.symm ▸ C.open_intoCurve
    exact IsOpenImmersion.of_comp v (pullback.fst p f)
  have hs : Spec.map C.sectionRing ≫ v = G.prestable.marks k := by
    apply pullback.hom_ext
    · rw [Category.assoc, hv₁, C.intoCurve_mark]
      exact (cartesianMarks_fst p f F.prestable.marks F.prestable.section_eq k).symm
    · rw [Category.assoc, hv₂, ← Spec.map_comp, C.sectionRing_ground, Spec.map_id T]
      exact (G.prestable.section_eq k).symm
  have hnonempty : Nonempty (Spec T) := by
    have hx : x ∈ (C.baseOpen : Set S) := C.point_mem
    have hxr : x ∈ Set.range f := C.baseAffine.range_fromSpec.symm ▸ hx
    obtain ⟨t, _⟩ := hxr
    exact ⟨t⟩
  have hT : Nontrivial T := PrimeSpectrum.nonempty_iff_nontrivial.mp hnonempty
  obtain ⟨e⟩ := stableMarkedCotangent_standardSmoothChart_trivialization a G k v hv₂ hs
  have hbase := stableMarkedCotangent_openBaseChange_isIso F f k
  exact ⟨C.baseOpen, C.baseAffine, C.point_mem,
    ⟨@asIso _ _ _ _ (stableMarkedCotangent_baseChangeMap F f k) hbase ≪≫ e⟩⟩

/-- The intrinsic conormal of every original stable mark is a locally free
sheaf, with one generator on each member of the actual affine cover. -/
theorem stableMarkedCotangent_locallyFree {S : Scheme.{0}} {g n : ℕ}
    (F : StableMarkedCurveFamily S g n) (k : Fin n) :
    (markedCotangent F k).IsLocallyFree := by
  classical
  let M := markedCotangent F k
  choose W hW hxW e using fun x => stableMarkedCotangent_locallyTrivial F k x
  have hcover : iSup W = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxW x⟩
  let frame (x : S) : M.restrict (W x).ι ≅ unit (W x).toScheme :=
    (Scheme.Modules.restrictFunctorIsoPullback (W x).ι).app M ≪≫
      (Scheme.Modules.pullbackCongr (hW x).isoSpec_hom_fromSpec.symm).app M ≪≫
      ((Scheme.Modules.pullbackComp (hW x).isoSpec.hom (hW x).fromSpec).app M).symm ≪≫
      (Scheme.Modules.pullback (hW x).isoSpec.hom).mapIso (e x).some ≪≫
      WP.Geometry.GlobalConormal.unitPullbackIso (hW x).isoSpec.hom
  let overFrame (x : S) : M.over (W x) ≅ (unit S).over (W x) :=
    (Scheme.Modules.overEquiv (W x)).fullyFaithfulFunctor.preimageIso
      ((Scheme.Modules.overFunctorEquiv (W x)).app M ≪≫ frame x ≪≫
        (Scheme.Modules.restrictUnitIso (W x).ι).symm ≪≫
        ((Scheme.Modules.overFunctorEquiv (W x)).app (unit S)).symm)
  let freeOne (x : S) : SheafOfModules.free (R := S.ringCatSheaf.over (W x)) PUnit ≅
      M.over (W x) :=
    coproductUniqueIso (fun _ : PUnit => SheafOfModules.unit (S.ringCatSheaf.over (W x))) ≪≫
      (overFrame x).symm
  let q : SheafOfModules.LocalGeneratorsData M :=
    { I := S
      X := W
      coversTop := (Opens.coversTop_iff S W).mpr hcover
      generators x := (SheafOfModules.free.generatingSections PUnit).ofEpi (freeOne x).hom }
  have hq : q.IsLocallyFreeData := by
    constructor
    intro x
    change IsIso (((SheafOfModules.free.generatingSections PUnit).ofEpi (freeOne x).hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    erw [Category.id_comp]
    exact (freeOne x).isIso_hom
  exact q.isLocallyFree

end WP.AlgebraicGeometry.MarkedCurves
