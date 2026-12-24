import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! A graded ring map induces the actual morphism of projective spectra
as soon as the images of its positive standard opens cover the source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A B σ τ : Type} [CommRing A] [CommRing B]
  [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
  {G : ℕ → σ} {H : ℕ → τ} [GradedRing G] [GradedRing H] (f : G →+*ᵍ H)

private theorem awayMap_natural {d e : ℕ} {s t u : A}
    (hs : s ∈ G d) (ht : t ∈ G e) (hu : u = s * t) :
    (awayMap H (f.map_mem ht) ((congrArg f hu).trans (map_mul f s t))).comp (Away.map f s) =
      (Away.map f u).comp (awayMap G ht hu) := by
  apply RingHom.ext
  intro x
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective G hs x
  simp only [RingHom.comp_apply, Away.map_mk, awayMap_mk, map_mul, map_pow]
  rfl

private abbrev image_ι {d : ℕ} {s : A} (hs : s ∈ G d) (hd : 0 < d) :=
  Proj.awayι H (f s) (f.map_mem hs) hd

private abbrev chart_map {d : ℕ} {s : A} (hs : s ∈ G d) (hd : 0 < d) :=
  Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ Proj.awayι G s hs hd

set_option maxHeartbeats 1100000 in
-- Compare the actual localization maps on the product of the two denominators.
private theorem chart_compatible {d e : ℕ} {s t : A}
    (hs : s ∈ G d) (ht : t ∈ G e) (hd : 0 < d) (he : 0 < e) :
    pullback.fst (image_ι f hs hd) (image_ι f ht he) ≫ chart_map f hs hd =
      pullback.snd (image_ι f hs hd) (image_ι f ht he) ≫ chart_map f ht he := by
  let u := s * t
  have hu : f u = f s * f t := map_mul f s t
  let E := Proj.pullbackAwayιIso H (f.map_mem hs) hd (f.map_mem ht) he hu
  apply (cancel_epi E.inv).mp
  rw [← Category.assoc, ← Category.assoc]
  change (E.inv ≫ pullback.fst (image_ι f hs hd) (image_ι f ht he)) ≫ chart_map f hs hd =
    (E.inv ≫ pullback.snd (image_ι f hs hd) (image_ι f ht he)) ≫ chart_map f ht he
  have hf : E.inv ≫ pullback.fst (image_ι f hs hd) (image_ι f ht he) =
      Spec.map (CommRingCat.ofHom (awayMap H (f.map_mem ht) hu)) :=
    Proj.pullbackAwayιIso_inv_fst H (f.map_mem hs) hd (f.map_mem ht) he hu
  have hg : E.inv ≫ pullback.snd (image_ι f hs hd) (image_ι f ht he) =
      Spec.map (CommRingCat.ofHom (awayMap H (f.map_mem hs) (hu.trans (mul_comm _ _)))) :=
    Proj.pullbackAwayιIso_inv_snd H (f.map_mem hs) hd (f.map_mem ht) he hu
  rw [hf, hg]
  change Spec.map (CommRingCat.ofHom (awayMap H (f.map_mem ht) hu)) ≫
      Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ Proj.awayι G s hs hd =
    Spec.map (CommRingCat.ofHom (awayMap H (f.map_mem hs) (hu.trans (mul_comm _ _)))) ≫
      Spec.map (CommRingCat.ofHom (Away.map f t)) ≫ Proj.awayι G t ht he
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  have h₁ := awayMap_natural f hs ht (show u = s * t from rfl)
  have h₂ := awayMap_natural f ht hs (show u = t * s by exact mul_comm _ _)
  change Spec.map (CommRingCat.ofHom
      ((awayMap H (f.map_mem ht) hu).comp (Away.map f s))) ≫ Proj.awayι G s hs hd =
    Spec.map (CommRingCat.ofHom
      ((awayMap H (f.map_mem hs) (hu.trans (mul_comm _ _))).comp (Away.map f t))) ≫
      Proj.awayι G t ht he
  simp only [h₁, h₂, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    Proj.SpecMap_awayMap_awayι]
  rfl

private theorem chart_preimage {d e : ℕ} {s t : A}
    (hs : s ∈ G d) (ht : t ∈ G e) (hd : 0 < d) (he : 0 < e) :
    chart_map f hs hd ⁻¹ᵁ Proj.basicOpen G t = image_ι f hs hd ⁻¹ᵁ Proj.basicOpen H (f t) := by
  let U : (Spec (CommRingCat.of (Away G s))).Opens :=
    PrimeSpectrum.basicOpen (Away.isLocalizationElem hs ht)
  let V : (Spec (CommRingCat.of (Away H (f s)))).Opens :=
    PrimeSpectrum.basicOpen (Away.isLocalizationElem (f.map_mem hs) (f.map_mem ht))
  have hG : Proj.awayι G s hs hd ⁻¹ᵁ Proj.basicOpen G t = U :=
    Proj.awayι_preimage_basicOpen G hs hd ht he
  have hH : image_ι f hs hd ⁻¹ᵁ Proj.basicOpen H (f t) = V :=
    Proj.awayι_preimage_basicOpen H (f.map_mem hs) hd (f.map_mem ht) he
  rw [hH, chart_map, Scheme.Hom.comp_preimage, hG]
  have h : Away.map f s (Away.isLocalizationElem hs ht) =
      Away.isLocalizationElem (f.map_mem hs) (f.map_mem ht) := by
    unfold Away.isLocalizationElem
    simp only [Away.map_mk, map_pow]
    rfl
  ext1
  change (PrimeSpectrum.comap (Away.map f s)) ⁻¹'
    (PrimeSpectrum.basicOpen (Away.isLocalizationElem hs ht) : Set _) =
      PrimeSpectrum.basicOpen (Away.isLocalizationElem (f.map_mem hs) (f.map_mem ht))
  rw [← h]
  rfl

set_option maxHeartbeats 1200000 in
-- The original source standard opens give an actual open cover for scheme gluing.
/-- The local maps on the original homogeneous localization algebras
glue when the image denominators cover the source. -/
theorem exists_actualProj_gradedMapOfCover
    {ι : Type} (d : ι → ℕ) (s : ι → A) (hs : ∀ i, s i ∈ G (d i))
    (hd : ∀ i, 0 < d i) (hCover : ∀ x : Proj H, ∃ i, x ∈ Proj.basicOpen H (f (s i))) :
    ∃ g : Proj H ⟶ Proj G,
      (∀ i, image_ι f (hs i) (hd i) ≫ g = chart_map f (hs i) (hd i)) ∧
      ∀ {e : ℕ} {t : A}, t ∈ G e → 0 < e →
        g ⁻¹ᵁ Proj.basicOpen G t = Proj.basicOpen H (f t) := by
  have hCov (x : Proj H) : ∃ i, x ∈ Set.range (image_ι f (hs i) (hd i)) := by
    obtain ⟨i, hi⟩ := hCover x
    refine ⟨i, ?_⟩
    change x ∈ (image_ι f (hs i) (hd i)).opensRange
    rwa [Proj.opensRange_awayι]
  let U : (Proj H).OpenCover := Scheme.Cover.mkOfCovers ι
    (fun i => Spec (CommRingCat.of (Away H (f (s i)))))
    (fun i => image_ι f (hs i) (hd i)) hCov (fun _ => inferInstance)
  let a (i : ι) := chart_map f (hs i) (hd i)
  have ha (i j : ι) : pullback.fst (U.f i) (U.f j) ≫ a i =
      pullback.snd (U.f i) (U.f j) ≫ a j := chart_compatible f (hs i) (hs j) (hd i) (hd j)
  let g := U.glueMorphisms a ha
  have hg (i : ι) : image_ι f (hs i) (hd i) ≫ g = chart_map f (hs i) (hd i) :=
    U.ι_glueMorphisms a ha i
  refine ⟨g, hg, ?_⟩
  intro e t ht he
  ext x
  obtain ⟨i, y, rfl⟩ := hCov x
  have hy : image_ι f (hs i) (hd i) ⁻¹ᵁ (g ⁻¹ᵁ Proj.basicOpen G t) =
      image_ι f (hs i) (hd i) ⁻¹ᵁ Proj.basicOpen H (f t) := by
    rw [← Scheme.Hom.comp_preimage, hg]
    exact chart_preimage f (hs i) ht (hd i) he
  exact SetLike.ext_iff.mp hy y

/-- A map glued from the actual standard charts has the same coordinate
readout on every positive homogeneous chart of the target. -/
theorem actualProj_gradedMapOfCover_onChart {ι : Type} {g : Proj H ⟶ Proj G}
    (d : ι → ℕ) (s : ι → A) (hs : ∀ i, s i ∈ G (d i)) (hd : ∀ i, 0 < d i)
    (hCover : ∀ x : Proj H, ∃ i, x ∈ Proj.basicOpen H (f (s i)))
    (hPatch : ∀ i, image_ι f (hs i) (hd i) ≫ g = chart_map f (hs i) (hd i))
    {e : ℕ} {t : A} (ht : t ∈ G e) (he : 0 < e) :
    image_ι f ht he ≫ g = chart_map f ht he := by
  let v := image_ι f ht he
  have hCov (x : Proj H) : ∃ i, x ∈ Set.range (image_ι f (hs i) (hd i)) := by
    obtain ⟨i, hi⟩ := hCover x
    refine ⟨i, ?_⟩
    change x ∈ (image_ι f (hs i) (hd i)).opensRange
    rwa [Proj.opensRange_awayι]
  let U : (Proj H).OpenCover := Scheme.Cover.mkOfCovers ι
    (fun i => Spec (CommRingCat.of (Away H (f (s i)))))
    (fun i => image_ι f (hs i) (hd i)) hCov (fun _ => inferInstance)
  apply Scheme.Cover.hom_ext (U.pullback₁ v)
  intro i
  change ι at i
  let c := U.pullbackHom v i
  let j := (U.pullback₁ v).f i
  have hSquare : j ≫ v = c ≫ U.f i := (U.pullbackHom_map v i).symm
  calc
    j ≫ v ≫ g = c ≫ U.f i ≫ g := by rw [← Category.assoc, hSquare, Category.assoc]
    _ = c ≫ chart_map f (hs i) (hd i) := congrArg (c ≫ ·) (hPatch i)
    _ = j ≫ chart_map f ht he := (chart_compatible f ht (hs i) he (hd i)).symm

end WP.AlgebraicGeometry.MarkedCurves
