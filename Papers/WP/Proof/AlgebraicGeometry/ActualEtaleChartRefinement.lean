import Papers.WP.Proof.AlgebraicGeometry.ActualAffineEtaleChartRefinement

/-! Étaleness on a quasi-compact source descends by finitely many
actual affine source and target restrictions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {Y Z S T : Scheme.{0}} (p : Y ⟶ S) (g : Z ⟶ Y)
  {V : Y.Opens} {U : Z.Opens} (h : U ≤ g ⁻¹ᵁ V)

private abbrev r := g.resLE V U h
private abbrev pV := V.ι ≫ p

private theorem restrictProjection : r g h ≫ pV p (V := V) = U.ι ≫ (g ≫ p) := by
  rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]

variable (s : T ⟶ S)

private def restrictionIso :
    pullback s (r g h ≫ pV p (V := V)) ≅ pullback s (U.ι ≫ (g ≫ p)) :=
  pullback.congrHom rfl (restrictProjection p g h)

private def sourceInclusion : pullback s (r g h ≫ pV p (V := V)) ⟶ pullback s (g ≫ p) :=
  (restrictionIso p g h s).hom ≫ actualCartesianChartMap (g ≫ p) U.ι s

private theorem congrHom_fst {A : Scheme.{0}} {f f' : A ⟶ S} (e : f = f') :
    (pullback.congrHom (rfl : s = s) e).hom ≫ pullback.fst s f' = pullback.fst s f := by
  subst f'
  simp [pullback.congrHom]

@[reassoc]
private theorem congrHom_snd {A : Scheme.{0}} {f f' : A ⟶ S} (e : f = f') :
    (pullback.congrHom (rfl : s = s) e).hom ≫ pullback.snd s f' = pullback.snd s f := by
  subst f'
  simp [pullback.congrHom]

private theorem restrictionComparison :
    actualCartesianChartMap (pV p) (r g h) s ≫ actualCartesianChartMap p V.ι s =
      sourceInclusion p g h s ≫ actualCartesianChartMap p g s := by
  apply pullback.hom_ext
  · simp only [sourceInclusion, Category.assoc, actualCartesianChartMap_fst,
      restrictionIso, congrHom_fst]
  · simp only [sourceInclusion, Category.assoc, restrictionIso]
    rw [actualCartesianChartMap_snd p V.ι s, actualCartesianChartMap_snd p g s,
      actualCartesianChartMap_snd_assoc (pV p) (r g h) s,
      actualCartesianChartMap_snd_assoc (g ≫ p) U.ι s, congrHom_snd_assoc]
    exact congrArg (fun k : U.toScheme ⟶ Y ↦ pullback.snd s (r g h ≫ pV p) ≫ k)
      (g.resLE_comp_ι h)

private instance sourceInclusion_isOpenImmersion :
    IsOpenImmersion (sourceInclusion p g h s) := by
  let _ : IsOpenImmersion (actualCartesianChartMap (g ≫ p) U.ι s) :=
    MorphismProperty.of_isPullback
      (actualCartesianChartMap_isPullback (g ≫ p) U.ι s).flip inferInstance
  change IsOpenImmersion
    ((restrictionIso p g h s).hom ≫ actualCartesianChartMap (g ≫ p) U.ι s)
  infer_instance

private theorem restrictionEtale [Etale (actualCartesianChartMap p g s)] :
    Etale (actualCartesianChartMap (pV p) (r g h) s) := by
  let v := actualCartesianChartMap p V.ι s
  let _ : IsOpenImmersion v := MorphismProperty.of_isPullback
    (actualCartesianChartMap_isPullback p V.ι s).flip inferInstance
  let _ : Etale (actualCartesianChartMap (pV p) (r g h) s ≫ v) := by
    change Etale (actualCartesianChartMap (pV p) (r g h) s ≫
      actualCartesianChartMap p V.ι s)
    rw [restrictionComparison p g h s]
    infer_instance
  exact Etale.of_comp _ v

private theorem sourceInclusion_surjOn
    {z : ↥(pullback s (g ≫ p))} (hz : pullback.snd s (g ≫ p) z ∈ U) :
    z ∈ Set.range (sourceInclusion p g h s) := by
  let u : U.toScheme := ⟨pullback.snd s (g ≫ p) z, hz⟩
  obtain ⟨x, hx, _⟩ := Scheme.exists_preimage_of_isPullback
    (actualCartesianChartMap_isPullback (g ≫ p) U.ι s) z u rfl
  obtain ⟨y, rfl⟩ := (restrictionIso p g h s).hom.homeomorph.surjective x
  exact ⟨y, hx⟩

variable {I : Type} [Category.{0} I] [IsCofiltered I]
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (c : Cone D) (q : c.pt ⟶ S)

set_option maxHeartbeats 1800000 in
-- Each local chart is carried by literal Cartesian affine restrictions of both original schemes.
/-- A locally finitely presented map with quasi-compact source and an étale original
scalar extension is étale on a genuine later scalar extension of the
chosen original map. -/
theorem exists_actualCartesianEtaleChartRefinement
    [IsAffine S] [CompactSpace Z] [LocallyOfFinitePresentation p]
    [LocallyOfFinitePresentation g]
    [∀ i, IsAffine (D.obj i)] [∀ i, IsLocallyNoetherian (D.obj i)]
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    (hq : ∀ i, c.π.app i ≫ t.app i = q) (hc : IsLimit c)
    [Etale (actualCartesianChartMap p g q)] :
    ∃ j : I, Etale (actualCartesianChartMap p g (t.app j)) := by
  classical
  have hLocal (z : Z) :
      ∃ (V : Y.Opens) (_ : IsAffineOpen V) (U : Z.Opens) (_ : IsAffineOpen U),
        z ∈ U ∧ U ≤ g ⁻¹ᵁ V := by
    obtain ⟨V, hV, hz, _⟩ := exists_isAffineOpen_mem_and_subset
      (U := (⊤ : Y.Opens)) (show g z ∈ (⊤ : Y.Opens) from trivial)
    obtain ⟨U, hU, h, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := g ⁻¹ᵁ V) hz
    exact ⟨V, hV, U, hU, h, hVU⟩
  choose V hV U hU hZ hUV using hLocal
  let O (z : Z) := (U z : Set Z)
  have hCover : (Set.univ : Set Z) ⊆ ⋃ z, O z := by
    intro z _
    exact Set.mem_iUnion.mpr ⟨z, hZ z⟩
  have hCompact : IsCompact (Set.univ : Set Z) := isCompact_univ
  obtain ⟨f, hf⟩ := hCompact.elim_finite_subcover O (fun z ↦ (U z).isOpen) hCover
  let J := ↥f
  let p' (z : J) := pV p (V := V z.1)
  let g' (z : J) := r g (hUV z.1)
  have hEach (z : J) : ∃ i : I, Etale (actualCartesianChartMap (p' z) (g' z) (t.app i)) := by
    let _ : IsAffine (V z.1).toScheme := hV z.1
    let _ : IsAffine (U z.1).toScheme := hU z.1
    let _ : LocallyOfFinitePresentation (p' z) := inferInstanceAs
      (LocallyOfFinitePresentation ((V z.1).ι ≫ p))
    let _ : LocallyOfFinitePresentation (g' z) := inferInstanceAs
      (LocallyOfFinitePresentation (g.resLE (V z.1) (U z.1) (hUV z.1)))
    let _ : Etale (actualCartesianChartMap (p' z) (g' z) q) :=
      restrictionEtale p g (hUV z.1) q
    exact exists_actualCartesianAffineEtaleChartRefinement (p' z) (g' z) D t c q hq hc
  choose i hi using hEach
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  refine ⟨k, ?_⟩
  let s := t.app k
  let j (z : J) := sourceInclusion p g (hUV z.1) s
  have _ (z : J) : IsOpenImmersion (j z) := inferInstanceAs
    (IsOpenImmersion (sourceInclusion p g (hUV z.1) s))
  let W (z : J) := (j z).opensRange
  have hSup : ⨆ z, W z = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨x, hx, hU⟩ := Set.mem_iUnion₂.mp (hf (Set.mem_univ (pullback.snd s (g ≫ p) z)))
    exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, sourceInclusion_surjOn p g (hUV x) s hU⟩
  apply (IsZariskiLocalAtSource.iff_of_iSup_eq_top W (P := @Etale) hSup).mpr
  intro z
  obtain ⟨u⟩ := hk (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩)
  let _ : Etale (actualCartesianChartMap (p' z) (g' z) s) :=
    MorphismProperty.of_isPullback
      (actualCartesianChartMap_transition_isPullback (p' z) (g' z) D t u).flip (hi z)
  let v := actualCartesianChartMap p (V z.1).ι s
  let _ : IsOpenImmersion v := MorphismProperty.of_isPullback
    (actualCartesianChartMap_isPullback p (V z.1).ι s).flip inferInstance
  have hEtale : Etale (j z ≫ actualCartesianChartMap p g s) := by
    change Etale (sourceInclusion p g (hUV z.1) s ≫ actualCartesianChartMap p g s)
    rw [← restrictionComparison p g (hUV z.1) s]
    exact inferInstanceAs (Etale (actualCartesianChartMap (p' z) (g' z) s ≫ v))
  apply (MorphismProperty.cancel_left_of_respectsIso @Etale (j z).isoOpensRange.hom _).mp
  simpa only [W, Scheme.Hom.isoOpensRange_hom_ι_assoc] using hEtale

end WP.AlgebraicGeometry.MarkedCurves
