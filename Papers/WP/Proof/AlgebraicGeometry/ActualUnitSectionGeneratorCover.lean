import Papers.WP.Proof.AlgebraicGeometry.ActualUnitSectionGeneratorLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorSectionVanishing

/-! Recover the original open on which a genuine section is a generator,
with the actual image of any generating pullback inside that open. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.BaseChange
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

/-- The actual unit-source maps generate either before or after identifying
the two-stage pullback with the original composite pullback. -/
theorem actualMarkedLinePullSection_isIso_comp_iff {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
    {M : X.Modules} (t : unit X ⟶ M) :
    IsIso (pull g (pull f t)) ↔ IsIso (pull (g ≫ f) t) := by
  let d := (Scheme.Modules.pullbackComp g f).hom.app M
  have h : pull g (pull f t) ≫ d = pull (g ≫ f) t := actualUnitSourceSection_pullbackComp g f t
  constructor
  · intro hi
    rw [← h]
    infer_instance
  · intro hi
    have hComp : IsIso (pull g (pull f t) ≫ d) := h.symm ▸ hi
    exact IsIso.of_isIso_comp_right (pull g (pull f t)) d

private theorem iso_pull_of_iso {X Y : Scheme.{0}} (f : Y ⟶ X) {M : X.Modules}
    (t : unit X ⟶ M) [IsIso t] : IsIso (pull f t) := by
  change IsIso ((unitPullbackIso f).inv ≫ (Scheme.Modules.pullback f).map t)
  infer_instance

set_option maxHeartbeats 1600000 in
-- Each original generator is kept on its literal nonvanishing chart and source.
/-- The image of any actual map along which the section generates lies
in an original open on which the same whole section generates. -/
theorem exists_actualUnitSection_generator_open_containing_image {X Y : Scheme.{0}}
    (f : Y ⟶ X) {M : X.Modules} (t : unit X ⟶ M) [IsIso (pull f t)]
    (hFrames : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (((Scheme.Modules.pullback U.ι).obj M) ≅ unit U.toScheme)) :
    ∃ W : X.Opens, Set.range f ⊆ W ∧ IsIso (pull W.ι t) := by
  classical
  choose U hU e using hFrames
  let V (i : X) := actualUnitSectionBasicOpen (e i).some (pull (U i).ι t)
  let v (i : X) : (V i).toScheme ⟶ X := (V i).ι ≫ (U i).ι
  let W : X.Opens := ⨆ i, (v i).opensRange
  let j := W.ι
  have vRange (i : X) : Set.range (v i) ⊆ Set.range j := by
    rw [Scheme.Opens.range_ι]
    exact le_iSup (fun i => (v i).opensRange) i
  let a (i : X) := IsOpenImmersion.lift j (v i) (vRange i)
  have ha (i : X) : a i ≫ j = v i := IsOpenImmersion.lift_fac _ _ _
  have hAIso (i : X) : IsOpenImmersion (a i) := inferInstance
  have hImage : Set.range f ⊆ W := by
    rintro _ ⟨y,rfl⟩
    let i := f y
    let T := f ⁻¹ᵁ U i
    let l := f.resLE (U i) T le_rfl
    have hl : l ≫ (U i).ι = T.ι ≫ f := f.resLE_comp_ι le_rfl
    have hIso : IsIso (pull (l ≫ (U i).ι) t) := by
      rw [hl]
      exact (actualMarkedLinePullSection_isIso_comp_iff f T.ι t).mp (iso_pull_of_iso T.ι (pull f t))
    let : IsIso (pull l (pull (U i).ι t)) :=
      (actualMarkedLinePullSection_isIso_comp_iff (U i).ι l t).mpr hIso
    let z : T.toScheme := ⟨y, hU i⟩
    have hz : l z ∈ V i :=
      actualUnitSection_image_subset_basicOpen (e i).some (pull (U i).ι t) l ⟨z,rfl⟩
    apply Opens.mem_iSup.mpr
    refine ⟨i,⟨⟨l z,hz⟩,?_⟩⟩
    exact congrArg (fun α : T.toScheme ⟶ X => α z) hl
  have hCover : ∀ w : W.toScheme, ∃ (i : X) (z : (V i).toScheme), a i z = w := by
    intro w
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp w.property
    obtain ⟨z,hz⟩ := hi
    refine ⟨i,z,?_⟩
    apply Subtype.ext
    exact (congrArg (fun α : (V i).toScheme ⟶ X => α z) (ha i)).trans hz
  let cover : W.toScheme.OpenCover := Scheme.Cover.mkOfCovers _ (fun i => (V i).toScheme) a
    (fun w => by obtain ⟨i,z,hz⟩ := hCover w; exact ⟨i,z,hz⟩) hAIso
  refine ⟨W,hImage,?_⟩
  apply isIso_of_openCover_pullbacks cover
  intro i
  have hvi : IsIso (pull (v i) t) :=
    (actualMarkedLinePullSection_isIso_comp_iff (U i).ι (V i).ι t).mp
      (actualUnitSection_isIso_on_basicOpen (e i).some (pull (U i).ι t))
  have hai : IsIso (pull (a i ≫ j) t) := by rw [ha]; exact hvi
  let : IsIso ((unitPullbackIso (a i)).inv ≫ ((Scheme.Modules.pullback (a i)).map (pull j t))) :=
    (actualMarkedLinePullSection_isIso_comp_iff j (a i) t).mpr hai
  exact IsIso.of_isIso_comp_left (unitPullbackIso (a i)).inv
    ((Scheme.Modules.pullback (a i)).map (pull j t))

end WP.AlgebraicGeometry.MarkedCurves
