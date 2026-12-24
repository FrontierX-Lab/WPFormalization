import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCoefficientSmoothOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualDisjointProperFiniteCoefficientModels
import Papers.WP.Proof.AlgebraicGeometry.StableOpenCoverLocalProperties

/-! Finitely many marks of a proper finite-coefficient model belong to the
actual relative smooth open at a later common coefficient stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage

private theorem exists_stage_of_monotone_open_cover
    {I : Type} [Category.{0} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
    [CompactSpace ↥c.pt] [∀ i, CompactSpace ↥(D.obj i)]
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    (U : ∀ i, (D.obj i).Opens)
    (hMono : ∀ {i j : I} (u : j ⟶ i), D.map u ⁻¹ᵁ U i ≤ U j)
    (hCover : ∀ x : c.pt, ∃ i, c.π.app i x ∈ U i) :
    ∃ i, U i = ⊤ := by
  let V (i : I) : c.pt.Opens := c.π.app i ⁻¹ᵁ U i
  have h : (Set.univ : Set c.pt) ⊆ ⋃ i, (V i : Set c.pt) := by
    intro x _
    exact Set.mem_iUnion.mpr (hCover x)
  have hCompact : IsCompact (Set.univ : Set c.pt) := isCompact_univ
  obtain ⟨s, hs⟩ := hCompact.elim_finite_subcover
    (fun i : I ↦ (V i : Set c.pt)) (fun i ↦ (V i).isOpen) h
  obtain ⟨j, hj⟩ := IsCofiltered.inf_objs_exists s
  have hTop : c.π.app j ⁻¹ᵁ U j = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    obtain ⟨u⟩ := hj hi
    apply hMono u
    change D.map u (c.π.app j x) ∈ U i
    rw [← Scheme.Hom.comp_apply, c.w]
    exact hx
  obtain ⟨k, u, hu⟩ := exists_map_eq_top D c hc (U j) hTop
  refine ⟨k, top_unique ?_⟩
  rw [← hu]
  exact hMono u

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]
  {w : Finset R} {Y : Scheme.{0}} (p : Y ⟶ stageSpec K R w)

private abbrev D := stages K R w
private abbrev t := toStage K R w
private abbrev c := stageCone K R w
private abbrev q := baseMap K R w
private abbrev hq := stageCone_base K R w
private abbrev A := actualBaseChangedAffineTransitionDiagram (D K R) (t K R) p
private abbrev L :=
  actualBaseChangedAffineTransitionCone (D K R) (t K R) p (c K R) (q K R) (hq K R)

variable (b : stageSpec K R w ⟶ Y) (hb : b ≫ p = 𝟙 _)

private abbrev a (i : Over (op w)) := actualScalarSection ((t K R).app i) p b hb
private abbrev a₀ := actualScalarSection (q K R) p b hb
private abbrev f (i : Over (op w)) := pullback.fst ((t K R).app i) p

private theorem original_section_compare (i : Over (op w)) :
    a₀ K R p b hb ≫ (L K R p).π.app i = (c K R).π.app i ≫ a K R p b hb i := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, actualScalarSection_fst, Category.comp_id]
    rw [show (L K R p).π.app i ≫ pullback.fst ((t K R).app i) p =
      pullback.fst (q K R) p ≫ (c K R).π.app i from pullback.lift_fst _ _ _,
      ← Category.assoc, actualScalarSection_fst, Category.id_comp]
  · rw [Category.assoc, Category.assoc, actualScalarSection_snd]
    rw [show (L K R p).π.app i ≫ pullback.snd ((t K R).app i) p =
      pullback.snd (q K R) p from pullback.lift_snd _ _ _, actualScalarSection_snd,
      ← Category.assoc, hq]

private theorem refined_section_compare {i j : Over (op w)} (u : j ⟶ i) :
    a K R p b hb j ≫ (A K R p).map u = (D K R).map u ≫ a K R p b hb i := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, actualScalarSection_fst, Category.comp_id]
    rw [show (A K R p).map u ≫ pullback.fst ((t K R).app i) p =
      pullback.fst ((t K R).app j) p ≫ (D K R).map u from pullback.lift_fst _ _ _,
      ← Category.assoc, actualScalarSection_fst, Category.id_comp]
  · rw [Category.assoc, Category.assoc, actualScalarSection_snd]
    rw [show (A K R p).map u ≫ pullback.snd ((t K R).app i) p =
      pullback.snd ((t K R).app j) p from pullback.lift_snd _ _ _, actualScalarSection_snd,
      ← Category.assoc]
    have h : (D K R).map u ≫ (t K R).app i = (t K R).app j := by
      simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] using
        (t K R).naturality u
    rw [h]

variable [LocallyOfFinitePresentation p] [IsProper p]

private instance stageLocallyFP (i : Over (op w)) :
    LocallyOfFinitePresentation (f K R p i) := MorphismProperty.pullback_fst _ _ inferInstance

private theorem mem_locus_of_smooth_affine_open {X S : Scheme.{0}} (r : X ⟶ S)
    [LocallyOfFinitePresentation r] (V : X.Opens) (h : Smooth (V.ι ≫ r))
    {x : X} (hx : x ∈ V) : x ∈ r.smoothLocus := by
  let _ : Smooth (V.ι ≫ r) := h
  have h' : (⟨x, hx⟩ : V.toScheme) ∈ V.ι ⁻¹ᵁ r.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
    exact Set.mem_univ _
  exact h'

omit [IsProper p] in
private theorem smoothOn_refine {i j : Over (op w)} (u : j ⟶ i)
    {x : (A K R p).obj j} (hx : (A K R p).map u x ∈ (f K R p i).smoothLocus) :
    x ∈ (f K R p j).smoothLocus := by
  let V := (f K R p i).smoothLocus
  let e := actualBaseChangedOverlapOpen_refinement_isPullback (D K R) (t K R) p u V
  let _ : Smooth (V.ι ≫ f K R p i) := smoothLocus_openRestriction_smooth _
  have hs : Smooth ((((A K R p).map u) ⁻¹ᵁ V).ι ≫ f K R p j) := by
    rw [← e.isoPullback_hom_fst]
    infer_instance
  exact mem_locus_of_smooth_affine_open (f K R p j) _ hs hx

private abbrev goodBase (i : Over (op w)) : ((D K R).obj i).Opens :=
  (a K R p b hb i) ⁻¹ᵁ (f K R p i).smoothLocus

omit [IsProper p] in
private theorem goodBase_refine {i j : Over (op w)} (u : j ⟶ i)
    {x : (D K R).obj j} (hx : (D K R).map u x ∈ goodBase K R p b hb i) :
    x ∈ goodBase K R p b hb j := by
  apply smoothOn_refine K R p u
  have h := congrArg (fun k : (D K R).obj j ⟶ (A K R p).obj i => k x)
    (refined_section_compare K R p b hb u)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
  exact h.symm ▸ hx

private theorem original_goodBase_at (x : Spec (CommRingCat.of R))
    (hs : let _ : LocallyOfFinitePresentation (pullback.fst (q K R) p) :=
      MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFinitePresentation p)
      a₀ K R p b hb x ∈ (pullback.fst (q K R) p).smoothLocus) :
    ∃ i : Over (op w), (c K R).π.app i x ∈ goodBase K R p b hb i := by
  let r := pullback.fst (q K R) p
  let _ : LocallyOfFinitePresentation r :=
    MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFinitePresentation p)
  obtain ⟨U, hU, hMem, hSub⟩ := exists_isAffineOpen_mem_and_subset (U := r.smoothLocus) hs
  have hSm : Smooth (U.ι ≫ r) := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    apply top_unique
    intro y _
    exact hSub y.property
  obtain ⟨i, V, _, hVU, hV⟩ :=
    exists_actualSmoothAffineOpenFiniteCoefficientRefinement K R p U hU hSm
  refine ⟨i, ?_⟩
  have hStage : (L K R p).π.app i (a₀ K R p b hb x) ∈ V := by
    change a₀ K R p b hb x ∈ (L K R p).π.app i ⁻¹ᵁ V
    rw [hVU]
    exact hMem
  have h := congrArg
    (fun k : Spec (CommRingCat.of R) ⟶ pullback ((t K R).app i) p => k x)
    (original_section_compare K R p b hb i)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
  change a K R p b hb i ((c K R).π.app i x) ∈ (f K R p i).smoothLocus
  have hm := mem_locus_of_smooth_affine_open (f K R p i) V hV hStage
  exact h ▸ hm

set_option maxHeartbeats 750000 in
/-- If the original pulled-back marked section is smooth, the same section
at some actual finite refinement lies entirely in the relative smooth locus. -/
theorem exists_actualFiniteCoefficientSmoothSection
    (hs : let _ : LocallyOfFinitePresentation (pullback.fst (q K R) p) :=
      MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFinitePresentation p)
      ∀ x : Spec (CommRingCat.of R), a₀ K R p b hb x ∈ (pullback.fst (q K R) p).smoothLocus) :
    ∃ i : Over (op w), ∀ x : (D K R).obj i,
      a K R p b hb i x ∈ (f K R p i).smoothLocus := by
  have _ (i : Over (op w)) : CompactSpace ↥((D K R).obj i) := by
    change CompactSpace ↥(stageSpec K R i.left.unop)
    infer_instance
  obtain ⟨i, hi⟩ := exists_stage_of_monotone_open_cover (D K R) (c K R)
    (stageCone_isLimit K R w) (goodBase K R p b hb)
    (fun u _ hx ↦ goodBase_refine K R p b hb u hx)
    (fun x ↦ original_goodBase_at K R p b hb x (hs x))
  exact ⟨i, fun x ↦ show x ∈ goodBase K R p b hb i by rw [hi]; exact Set.mem_univ x⟩

omit b hb in
set_option maxHeartbeats 1200000 in
/-- One actual finite coefficient refinement simultaneously places the
finite ordered marks in their original relative smooth loci. -/
theorem exists_actualFiniteCoefficientSmoothSections
    {J : Type} [Finite J] (marks : J → (stageSpec K R w ⟶ Y))
    (hMarks : ∀ j, marks j ≫ p = 𝟙 _)
    (hs : let _ : LocallyOfFinitePresentation (pullback.fst (q K R) p) :=
      MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFinitePresentation p)
      ∀ (j : J) (x : Spec (CommRingCat.of R)),
        a₀ K R p (marks j) (hMarks j) x ∈ (pullback.fst (q K R) p).smoothLocus) :
    ∃ i : Over (op w), ∀ (j : J) (x : (D K R).obj i),
      a K R p (marks j) (hMarks j) i x ∈ (f K R p i).smoothLocus := by
  classical
  let _ := Fintype.ofFinite J
  choose i hi using fun j ↦ exists_actualFiniteCoefficientSmoothSection
    K R p (marks j) (hMarks j) (hs j)
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  refine ⟨k, fun j x ↦ ?_⟩
  obtain ⟨u⟩ := hk (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  exact goodBase_refine K R p (marks j) (hMarks j) u (hi j ((D K R).map u x))

end WP.AlgebraicGeometry.MarkedCurves
