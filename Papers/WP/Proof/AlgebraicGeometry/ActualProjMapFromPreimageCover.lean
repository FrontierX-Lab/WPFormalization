import Papers.WP.Proof.AlgebraicGeometry.ActualProjAwayProductMap
import Mathlib.AlgebraicGeometry.Gluing

/-! A graded map gives a genuine morphism wherever the inverse images of its charts cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
    {G : ℕ → σ} {H : ℕ → τ} [GradedRing G] [GradedRing H]
    {X : Scheme.{0}} (q : X ⟶ Proj H) (f : G →+*ᵍ H)

private abbrev U (s : A) := q ⁻¹ᵁ Proj.basicOpen H (f s)

private def liftChart {s : A} {d : ℕ} (hs : s ∈ G d) (hd : 0 < d)
    {W : X.Opens} (hW : W ≤ U q f s) :
    W.toScheme ⟶ Spec (CommRingCat.of (Away H (f s))) :=
  IsOpenImmersion.lift (Proj.awayι H (f s) (f.map_mem hs) hd) (W.ι ≫ q) (by
    rw [← Scheme.Hom.coe_opensRange (Proj.awayι H (f s) (f.map_mem hs) hd),
      Proj.opensRange_awayι]
    rintro _ ⟨x, rfl⟩
    exact hW x.property)

omit [AddSubgroupClass σ A] [GradedRing G] in
private theorem liftChart_fac {s : A} {d : ℕ} (hs : s ∈ G d) (hd : 0 < d)
    {W : X.Opens} (hW : W ≤ U q f s) :
    liftChart q f hs hd hW ≫ Proj.awayι H (f s) (f.map_mem hs) hd = W.ι ≫ q :=
  IsOpenImmersion.lift_fac _ _ _

/-- The actual map on one source open lying in the inverse image of a homogeneous chart. -/
def actualProjMapFromPreimageChart {s : A} {d : ℕ} (hs : s ∈ G d) (hd : 0 < d)
    {W : X.Opens} (hW : W ≤ U q f s) : W.toScheme ⟶ Proj G :=
  liftChart q f hs hd hW ≫ Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ Proj.awayι G s hs hd

/-- The chart uses the genuine lift of the original map to its affine source chart. -/
theorem exists_actualProjMapFromPreimageChart_lift {s : A} {d : ℕ} (hs : s ∈ G d) (hd : 0 < d)
    {W : X.Opens} (hW : W ≤ U q f s) :
    ∃ l : W.toScheme ⟶ Spec (CommRingCat.of (Away H (f s))),
      l ≫ Proj.awayι H (f s) (f.map_mem hs) hd = W.ι ≫ q ∧
      actualProjMapFromPreimageChart q f hs hd hW =
        l ≫ Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ Proj.awayι G s hs hd :=
  ⟨liftChart q f hs hd hW, liftChart_fac q f hs hd hW, rfl⟩

private theorem chart_restrict {s : A} {d : ℕ} (hs : s ∈ G d) (hd : 0 < d)
    {W : X.Opens} (hW : W ≤ U q f s) :
    X.homOfLE hW ≫ actualProjMapFromPreimageChart q f hs hd le_rfl =
      actualProjMapFromPreimageChart q f hs hd hW := by
  have hLift : X.homOfLE hW ≫ liftChart q f hs hd le_rfl = liftChart q f hs hd hW := by
    apply (cancel_mono (Proj.awayι H (f s) (f.map_mem hs) hd)).mp
    rw [Category.assoc, liftChart_fac, liftChart_fac, ← Category.assoc, Scheme.homOfLE_ι]
  simp only [actualProjMapFromPreimageChart, ← Category.assoc, hLift]

private theorem chart_product_left {s t : A} {d e : ℕ}
    (hs : s ∈ G d) (ht : t ∈ G e) (hd : 0 < d)
    {W : X.Opens} (hW : W ≤ U q f s) (hp : W ≤ U q f (s * t)) :
    actualProjMapFromPreimageChart q f hs hd hW =
      actualProjMapFromPreimageChart q f (SetLike.mul_mem_graded hs ht)
        (hd.trans_le (Nat.le_add_right d e)) hp := by
  let l := awayMap H (f := f s) (f.map_mem ht) (map_mul f s t)
  let r := awayMap G (f := s) ht rfl
  let hde := hd.trans_le (Nat.le_add_right d e)
  let hst := SetLike.mul_mem_graded hs ht
  have hLeft : Spec.map (CommRingCat.ofHom l) ≫ Proj.awayι H (f s) (f.map_mem hs) hd =
      Proj.awayι H (f (s * t)) (f.map_mem hst) hde :=
    Proj.SpecMap_awayMap_awayι H (f.map_mem hs) hd (f.map_mem ht) (map_mul f s t)
  have hRight : Spec.map (CommRingCat.ofHom r) ≫ Proj.awayι G s hs hd =
      Proj.awayι G (s * t) hst hde :=
    Proj.SpecMap_awayMap_awayι G hs hd ht rfl
  have hLift : liftChart q f hs hd hW =
      liftChart q f hst hde hp ≫ Spec.map (CommRingCat.ofHom l) := by
    apply (cancel_mono (Proj.awayι H (f s) (f.map_mem hs) hd)).mp
    rw [liftChart_fac, Category.assoc, hLeft, liftChart_fac]
  have hRing : Spec.map (CommRingCat.ofHom l) ≫ Spec.map (CommRingCat.ofHom (Away.map f s)) =
      Spec.map (CommRingCat.ofHom (Away.map f (s * t))) ≫ Spec.map (CommRingCat.ofHom r) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact (actualAwayMap_gradedMap_comp f hs ht).symm
  unfold actualProjMapFromPreimageChart
  rw [hLift, Category.assoc, ← Category.assoc (Spec.map (CommRingCat.ofHom l)), hRing]
  simp only [Category.assoc, hRight]

private theorem chart_congr {s t : A} {d e : ℕ} (h : s = t) (hde : d = e)
    (hs : s ∈ G d) (ht : t ∈ G e) (hd : 0 < d) (he : 0 < e)
    {W : X.Opens} (hW : W ≤ U q f s) (hW' : W ≤ U q f t) :
    actualProjMapFromPreimageChart q f hs hd hW = actualProjMapFromPreimageChart q f ht he hW' := by
  subst t
  subst e
  rfl

private theorem chart_overlap {s t : A} {d e : ℕ}
    (hs : s ∈ G d) (ht : t ∈ G e) (hd : 0 < d) (he : 0 < e)
    {W : X.Opens} (hW : W ≤ U q f s) (hW' : W ≤ U q f t) :
    actualProjMapFromPreimageChart q f hs hd hW = actualProjMapFromPreimageChart q f ht he hW' := by
  have hOpen : U q f (s * t) = U q f s ⊓ U q f t := by
    simp only [U, map_mul, Proj.basicOpen_mul, Scheme.Hom.preimage_inf]
  have hProd : W ≤ U q f (s * t) := hOpen.symm ▸ le_inf hW hW'
  have hProd' : W ≤ U q f (t * s) := mul_comm s t ▸ hProd
  rw [chart_product_left q f hs ht hd hW hProd, chart_product_left q f ht hs he hW' hProd']
  exact chart_congr q f (mul_comm s t) (Nat.add_comm d e) _ _ _ _ _ _

private theorem chart_preimage {s t : A} {d e : ℕ}
    (hs : s ∈ G d) (ht : t ∈ G e) (hd : 0 < d) (he : 0 < e)
    {W : X.Opens} (hW : W ≤ U q f s) :
    (actualProjMapFromPreimageChart q f hs hd hW) ⁻¹ᵁ Proj.basicOpen G t =
      W.ι ⁻¹ᵁ U q f t := by
  have hElem : Away.map f s (Away.isLocalizationElem hs ht) =
      Away.isLocalizationElem (f.map_mem hs) (f.map_mem ht) := by
    apply HomogeneousLocalization.val_injective
    simp only [Away.isLocalizationElem, Away.map_mk, Away.val_mk, map_pow]
    rfl
  have hMap : Spec.map (CommRingCat.ofHom (Away.map f s)) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (Away.isLocalizationElem hs ht) =
        PrimeSpectrum.basicOpen (Away.isLocalizationElem (f.map_mem hs) (f.map_mem ht)) := by
    rw [← hElem]
    ext a
    rfl
  unfold actualProjMapFromPreimageChart U
  rw [← Scheme.Hom.comp_preimage, ← liftChart_fac q f hs hd hW]
  simp only [Scheme.Hom.comp_preimage]
  have hAway : Proj.awayι H (f s) (f.map_mem hs) hd ⁻¹ᵁ Proj.basicOpen H (f t) =
      PrimeSpectrum.basicOpen (Away.isLocalizationElem (f.map_mem hs) (f.map_mem ht)) :=
    Proj.awayι_preimage_basicOpen (𝒜 := H) (f.map_mem hs) hd (f.map_mem ht) he
  rw [Proj.awayι_preimage_basicOpen (𝒜 := G) hs hd ht he]
  exact congrArg (fun V : (Spec (CommRingCat.of (Away H (f s)))).Opens =>
    liftChart q f hs hd hW ⁻¹ᵁ V) (hMap.trans hAway.symm)

variable {ι : Type} (s : ι → A) (d : ι → ℕ)
    (hs : ∀ i, s i ∈ G (d i)) (hd : ∀ i, 0 < d i)

private def cover (h : (⨆ i, U q f (s i)) = ⊤) : X.OpenCover :=
  Scheme.Cover.mkOfCovers ι (fun i => (U q f (s i)).toScheme) (fun i => (U q f (s i)).ι)
    (by
      intro x
      have hx : x ∈ (⨆ i, U q f (s i)) := h.symm ▸ Opens.mem_top x
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
      exact ⟨i, ⟨⟨x, hi⟩, rfl⟩⟩)
    (fun _ => inferInstance)

private theorem compatible (h : (⨆ i, U q f (s i)) = ⊤) (i j : ι) :
    pullback.fst ((cover q f s h).f i) ((cover q f s h).f j) ≫
        actualProjMapFromPreimageChart q f (hs i) (hd i) le_rfl =
      pullback.snd ((cover q f s h).f i) ((cover q f s h).f j) ≫
        actualProjMapFromPreimageChart q f (hs j) (hd j) le_rfl := by
  change pullback.fst (U q f (s i)).ι (U q f (s j)).ι ≫
      actualProjMapFromPreimageChart q f (hs i) (hd i) le_rfl =
    pullback.snd (U q f (s i)).ι (U q f (s j)).ι ≫
      actualProjMapFromPreimageChart q f (hs j) (hd j) le_rfl
  let hP := isPullback_opens_inf (U q f (s i)) (U q f (s j))
  apply (cancel_epi hP.isoPullback.hom).mp
  rw [← Category.assoc, ← Category.assoc hP.isoPullback.hom,
    hP.isoPullback_hom_fst, hP.isoPullback_hom_snd, chart_restrict, chart_restrict]
  exact chart_overlap q f (hs i) (hs j) (hd i) (hd j) inf_le_left inf_le_right

set_option maxHeartbeats 900000 in
-- Glue the actual affine coordinate maps only on the source where their inverse images cover.
/-- The graded map induces an original scheme morphism on any scheme
that maps to its chart domain. It gives the literal affine chart arrows and
has the same inverse images at all positive homogeneous basic opens. -/
theorem exists_actualProjMap_from_preimageCover (h : (⨆ i, U q f (s i)) = ⊤) :
    ∃ a : X ⟶ Proj G,
      (∀ i, (U q f (s i)).ι ≫ a = actualProjMapFromPreimageChart q f (hs i) (hd i) le_rfl) ∧
      (∀ {t : A} {e : ℕ}, t ∈ G e → 0 < e → a ⁻¹ᵁ Proj.basicOpen G t = U q f t) := by
  let C := cover q f s h
  let b (i : ι) := actualProjMapFromPreimageChart q f (hs i) (hd i)
    (le_rfl : U q f (s i) ≤ U q f (s i))
  let a := C.glueMorphisms b (compatible q f s d hs hd h)
  have ha (i : ι) : (U q f (s i)).ι ≫ a = b i := C.ι_glueMorphisms _ _ i
  refine ⟨a, ha, ?_⟩
  intro t e ht he
  ext x
  have hx : x ∈ (⨆ i, U q f (s i)) := h.symm ▸ Opens.mem_top x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let y : (U q f (s i)).toScheme := ⟨x, hi⟩
  change a ((U q f (s i)).ι y) ∈ Proj.basicOpen G t ↔ y ∈ (U q f (s i)).ι ⁻¹ᵁ U q f t
  change ((U q f (s i)).ι ≫ a) y ∈ Proj.basicOpen G t ↔ _
  rw [ha i]
  change y ∈ (b i) ⁻¹ᵁ Proj.basicOpen G t ↔ _
  rw [show b i ⁻¹ᵁ Proj.basicOpen G t = _ from chart_preimage q f (hs i) ht (hd i) he le_rfl]

end WP.AlgebraicGeometry.MarkedCurves
