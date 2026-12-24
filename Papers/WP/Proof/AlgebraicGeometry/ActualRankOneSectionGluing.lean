import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionCoordinates

/-! Recover an actual framed rank-one module from the section tuples
in its given frames on the actual original open cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} {M : X.Modules} (O : ι → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev transition (i j : ι) : Γ(X, O i ⊓ O j) :=
  actualOpenFrameTransition O F i j

private abbrev glued := actualZariskiGluedLine O (transition O F)

private abbrev window (V : X.Opens) (i : ι) := V ⊓ O i
private abbrev overlap (V : X.Opens) (i j : ι) := V ⊓ (O i ⊓ O j)

private theorem overlap_window_left (V : X.Opens) (i j : ι) :
    overlap O V i j ≤ window O V i := inf_le_inf_left _ inf_le_left

private theorem overlap_window_right (V : X.Opens) (i j : ι) :
    overlap O V i j ≤ window O V j := inf_le_inf_left _ inf_le_right

private abbrev mapSection {V W : X.Opens} (h : W ≤ V) (a : Γ(M, V)) : Γ(M, W) :=
  M.val.map (homOfLE h).op a

private abbrev mapCoeff {V W : X.Opens} (h : W ≤ V) (a : Γ(X, V)) : Γ(X, W) :=
  X.presheaf.map (homOfLE h).op a

private theorem mapSection_comp {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V) (s : Γ(M, U)) :
    mapSection k (mapSection h s) = mapSection (k.trans h) s :=
  (M.val.map_comp_apply (homOfLE h).op (homOfLE k).op s).symm

private abbrev frameAt (V : X.Opens) (i : ι) :
    Γ(M, window O V i) ≃ₗ[Γ(X, window O V i)] Γ(X, window O V i) :=
  actualOpenFrameSections (F i) inf_le_right

private abbrev coord (V : X.Opens) (s : Γ(M, V)) (i : ι) : Γ(X, window O V i) :=
  frameAt O F V i (mapSection inf_le_left s)

private def coordinateMap (V : X.Opens) (s : Γ(M, V)) : Γ(glued O F, V) :=
  ⟨coord O F V s, by
    intro i j
    let h := overlap_window_left O V i j
    let k := overlap_window_right O V i j
    change mapCoeff h (coord O F V s i) =
      mapCoeff (inf_le_right : overlap O V i j ≤ O i ⊓ O j) (transition O F i j) *
        mapCoeff k (coord O F V s j)
    have hl := actualOpenFrameSections_restrict (F i) inf_le_right h
      (mapSection (show window O V i ≤ V from inf_le_left) s)
    have hr := actualOpenFrameSections_restrict (F j) inf_le_right k
      (mapSection (show window O V j ≤ V from inf_le_left) s)
    change actualOpenFrameSections (F i) _ (mapSection h (mapSection inf_le_left s)) =
      mapCoeff h (coord O F V s i) at hl
    change actualOpenFrameSections (F j) _ (mapSection k (mapSection inf_le_left s)) =
      mapCoeff k (coord O F V s j) at hr
    rw [← hl, ← hr, mapSection_comp, mapSection_comp]
    exact actualOpenFrameTransition_sections O F _ _ (mapSection inf_le_left s)⟩

/-- The chosen frame coordinates give an actual module morphism from the
original line to the associated sheaf of compatible tuples. -/
def actualRankOneCoordinates : M ⟶ glued O F where
  val.app V := ModuleCat.ofHom
    { toFun := coordinateMap O F V.unop
      map_add' := by
        intro a b
        apply Subtype.ext
        funext i
        change coord O F V.unop (a + b) i = coord O F V.unop a i + coord O F V.unop b i
        simp only [coord, mapSection, map_add]
      map_smul' := by
        intro r a
        apply Subtype.ext
        funext i
        change coord O F V.unop (r • a) i =
          mapCoeff (inf_le_left : window O V.unop i ≤ V.unop) r * coord O F V.unop a i
        let h : window O V.unop i ≤ V.unop := inf_le_left
        have hs := M.val.map_smul (homOfLE h).op r a
        change mapSection h (r • a) = mapCoeff h r • mapSection h a at hs
        change frameAt O F V.unop i (mapSection h (r • a)) = _
        rw [hs]
        exact (frameAt O F V.unop i).map_smul (mapCoeff h r) (mapSection h a) }
  val.naturality {V W} e := by
    apply ModuleCat.hom_ext
    ext a
    apply Subtype.ext
    funext i
    let b : Γ(M, V.unop) := a
    let h := e.unop.le
    let k := inf_le_inf_right (O i) h
    change coord O F W.unop (mapSection h b) i = mapCoeff k (coord O F V.unop b i)
    have hc := actualOpenFrameSections_restrict (F i) inf_le_right k
      (mapSection (show window O V.unop i ≤ V.unop from inf_le_left) b)
    change frameAt O F W.unop i (mapSection k (mapSection inf_le_left b)) =
      mapCoeff k (coord O F V.unop b i) at hc
    change frameAt O F W.unop i (mapSection inf_le_left (mapSection h b)) = _
    rw [mapSection_comp] at hc ⊢
    exact hc

private abbrev moduleSheaf : TopCat.Sheaf Ab X.carrier := ⟨M.val.presheaf, M.isSheaf⟩

private theorem window_cover (cover : iSup O = ⊤) (V : X.Opens) :
    V ≤ ⨆ i, window O V i := by
  change V ≤ ⨆ i, V ⊓ O i
  rw [← inf_iSup_eq, cover, inf_top_eq]

private theorem coordinateMap_injective (cover : iSup O = ⊤) (V : X.Opens) :
    Function.Injective (coordinateMap O F V) := by
  intro a b h
  apply (moduleSheaf (M := M)).eq_of_locally_eq' (window O V) V
    (fun i => homOfLE (show window O V i ≤ V from inf_le_left)) (window_cover O cover V)
  intro i
  exact (frameAt O F V i).injective (congrArg (fun v : Γ(glued O F, V) => v.val i) h)

private theorem coordinateMap_surjective (cover : iSup O = ⊤) (V : X.Opens) :
    Function.Surjective (coordinateMap O F V) := by
  intro t
  let a (i : ι) : Γ(M, window O V i) := (frameAt O F V i).symm (t.val i)
  have hcompat : TopCat.Presheaf.IsCompatible (moduleSheaf (M := M)).presheaf
      (window O V) a := by
    intro i j
    let h := overlap_window_left O V i j
    let k := overlap_window_right O V i j
    have e : mapSection h (a i) = mapSection k (a j) := by
      apply (actualOpenFrameSections (F i) (h.trans inf_le_right)).injective
      rw [actualOpenFrameSections_restrict (F i) inf_le_right h,
        actualOpenFrameTransition_sections O F _ (k.trans inf_le_right),
        actualOpenFrameSections_restrict (F j) inf_le_right k]
      change mapCoeff h (frameAt O F V i ((frameAt O F V i).symm (t.val i))) =
        mapCoeff (inf_le_right : overlap O V i j ≤ O i ⊓ O j) (transition O F i j) *
          mapCoeff k (frameAt O F V j ((frameAt O F V j).symm (t.val j)))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact t.property i j
    let H : window O V i ⊓ window O V j ≤ overlap O V i j := by
      dsimp [window, overlap]
      exact le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
    have hh := congrArg (mapSection H) e
    change mapSection (show window O V i ⊓ window O V j ≤ window O V i from inf_le_left) (a i) =
      mapSection (show window O V i ⊓ window O V j ≤ window O V j from inf_le_right) (a j)
    simpa only [mapSection_comp] using hh
  obtain ⟨s, hs, _⟩ := (moduleSheaf (M := M)).existsUnique_gluing' (window O V) V
    (fun i => homOfLE (show window O V i ≤ V from inf_le_left)) (window_cover O cover V)
    a hcompat
  refine ⟨s, Subtype.ext (funext fun i => ?_)⟩
  change coord O F V s i = t.val i
  have hi : mapSection (show window O V i ≤ V from inf_le_left) s = a i := hs i
  change frameAt O F V i (mapSection inf_le_left s) = t.val i
  rw [hi]
  exact (frameAt O F V i).apply_symm_apply (t.val i)

/-- The actual line is reconstructed by gluing its chosen actual unit
frames, with their own exact transition coefficients. -/
def actualRankOneCoordinatesIso (cover : iSup O = ⊤) : M ≅ glued O F :=
  (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso <|
    PresheafOfModules.isoMk (fun V =>
      (LinearEquiv.ofBijective ((actualRankOneCoordinates O F).val.app V).hom
        ⟨coordinateMap_injective O F cover V.unop,
          coordinateMap_surjective O F cover V.unop⟩).toModuleIso)
      (fun {_ _} e => (actualRankOneCoordinates O F).val.naturality e)

end WP.AlgebraicGeometry
