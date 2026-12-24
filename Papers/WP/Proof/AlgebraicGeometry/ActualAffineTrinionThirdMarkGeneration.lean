import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionFiniteMarkEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionSelfFieldIso
import Papers.WP.Proof.AlgebraicGeometry.ActualUnitSectionGeneratorCover
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionNormalizedGeneration
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionMarkedProjectiveMorphism

/-! A normalized original Cartier section generates at the third mark:
the two finite marked values and actual field fibres determine the
nonvanishing at every original base point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ComponentStability WP.Geometry.SectionConormal WP.Geometry.RelativeP1
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

variable {R : Type} [CommRing R]
    (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)
private abbrev S := Spec (CommRingCat.of R)
private abbrev A := actualGenusZeroTrinionStableMarkedFamily F
private abbrev X := (A F).prestable.curve
private abbrev q := (A F).prestable.projection
private abbrev σ := (A F).prestable.marks
private abbrev M := actualSingleMarkDivisorLine (A F) 2
private abbrev t₀ := actualSingleMarkDivisorSection (A F) 2

private theorem thirdMark_originalFrames (z : S (R := R)) :
    ∃ U : (S (R := R)).Opens, z ∈ U ∧
      Nonempty (((Scheme.Modules.pullback U.ι).obj
          ((Scheme.Modules.pullback (σ F 2)).obj (M F))) ≅ unit U.toScheme) := by
  obtain ⟨W,hz,⟨e⟩⟩ := actualSingleMarkDivisorLine_locallyTrivial_over_any_base (A F) 2 (σ F 2 z)
  let U := (σ F 2) ⁻¹ᵁ W.val
  let j := (σ F 2).resLE W.val U le_rfl
  have hj : j ≫ W.val.ι = U.ι ≫ σ F 2 := (σ F 2).resLE_comp_ι le_rfl
  let a := (Scheme.Modules.restrictFunctorIsoPullback W.val.ι).app (M F)
  exact ⟨U,hz,⟨(Scheme.Modules.pullbackComp U.ι (σ F 2)).app (M F) ≪≫
    ((Scheme.Modules.pullbackCongr hj).app (M F)).symm ≪≫
    ((Scheme.Modules.pullbackComp j W.val.ι).app (M F)).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (a.symm ≪≫ e) ≪≫ unitPullbackIso j⟩⟩

private abbrev affineScalar (T : Type) [Field T] [Algebra R T] :=
  Spec.map (CommRingCat.ofHom (algebraMap R T))

set_option maxHeartbeats 300000 in
-- Compare the actual Cartier section under an arbitrary affine field scalar extension.
private theorem thirdMark_fieldGenerator
    (t : unit (X F) ⟶ M F) [IsIso (pull (σ F 0) (t₀ F))]
    [IsIso (pull (σ F 1) (t₀ F))]
    (ht₀ : actualMarkedLineRatio (t₀ F) (σ F 0) t = 0)
    (ht₁ : actualMarkedLineRatio (t₀ F) (σ F 1) t = 1)
    (T : Type) [Field T] [Algebra R T] :
    IsIso (pull (affineScalar T) (pull (σ F 2) t)) := by
  let a := affineScalar (R := R) T
  let B := cartesianStableFamily (A F) a
  let ρ := Polynomial.evalRingHom (0 : T)
  obtain ⟨bIso,bOver,bMarks⟩ := exists_actualTrinionFibre_markedSelfFieldIso F T a
  let b : MarkedFamilyIso B.prestable.projection (toBase T T ρ) B.prestable.marks
      (originalRelativeMark T (basePoint T T ρ)) :=
    ⟨bIso,bOver,fun i => (bMarks i).trans (originalRelativeMark_charts T T ρ i).symm⟩
  let f := pullback.fst (q F) a
  let e := actualSingleMarkDivisorLine_baseChangeIso (A F) a 2
  let u := pull f t ≫ e.hom
  let u₀ := actualSingleMarkDivisorSection B 2
  let τ := B.prestable.marks
  have hCanonical : pull f (t₀ F) ≫ e.hom = u₀ := by
    change (unitPullbackIso f).inv ≫ (Scheme.Modules.pullback f).map (t₀ F) ≫ e.hom = u₀
    rw [actualSingleMarkDivisorSection_baseChange]
    exact (unitPullbackIso f).inv_hom_id_assoc _
  have hm (i : Fin 3) : τ i ≫ f = a ≫ σ F i :=
    cartesianMarks_fst (q F) a (σ F) (A F).prestable.section_eq i
  let : IsIso (pull (τ 0) u₀) := actualTrinionFiniteMarkFrame B 0 (by decide)
  let : IsIso (pull (τ 1) u₀) := actualTrinionFiniteMarkFrame B 1 (by decide)
  have hu₀ : actualMarkedLineRatio u₀ (τ 0) u = 0 := by
    rw [actualMarkedLineRatio_affineBaseChange (σ F 0) (τ 0) f (hm 0)
      e (t₀ F) t u₀ u hCanonical rfl,ht₀,map_zero]
  have hu₁ : actualMarkedLineRatio u₀ (τ 1) u = 1 := by
    rw [actualMarkedLineRatio_affineBaseChange (σ F 1) (τ 1) f (hm 1)
      e (t₀ F) t u₀ u hCanonical rfl,ht₁,map_one]
  have hGen := actualTrinionNormalizedSection_generates_of_markedIso B T ρ b u hu₀ hu₁
  have hComp := (actualMarkedLinePullSection_isIso_of_transport_iff f (τ 2)
    e t u rfl).mp hGen
  rw [hm 2] at hComp
  exact (actualMarkedLinePullSection_isIso_comp_iff (σ F 2) a t).mpr hComp

set_option maxHeartbeats 180000 in
-- Every original base point is in the image of its actual residue field.
/-- A normalized original Cartier section generates at the third mark over
an arbitrary affine base. -/
theorem actualTrinion_normalizedSection_generates_at_thirdMark
    (t : unit (X F) ⟶ M F) [IsIso (pull (σ F 0) (t₀ F))]
    [IsIso (pull (σ F 1) (t₀ F))]
    (ht₀ : actualMarkedLineRatio (t₀ F) (σ F 0) t = 0)
    (ht₁ : actualMarkedLineRatio (t₀ F) (σ F 1) t = 1) :
    IsIso (pull (σ F 2) t) := by
  classical
  let w := pull (σ F 2) t
  have hNear (z : S (R := R)) :
      ∃ U : (S (R := R)).Opens, z ∈ U ∧ IsIso (pull U.ι w) := by
    let T := z.asIdeal.ResidueField
    let a := affineScalar (R := R) T
    let : IsIso (pull a w) := thirdMark_fieldGenerator F t ht₀ ht₁ T
    obtain ⟨U,hU,hIso⟩ := exists_actualUnitSection_generator_open_containing_image a w
      (thirdMark_originalFrames F)
    let g := Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of R) z).inv
    have hG : g ≫ a = (S (R := R)).fromSpecResidueField z :=
      Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (CommRingCat.of R) z
    let y := IsLocalRing.closedPoint ((S (R := R)).residueField z)
    have hz : a (g y) = z := by
      change (g ≫ a) y = z
      rw [hG,Scheme.fromSpecResidueField_apply]
    exact ⟨U,hU ⟨g y,hz⟩,hIso⟩
  choose U hU hIso using hNear
  have hCover : iSup U = ⊤ := by
    apply top_unique
    intro z _
    exact Opens.mem_iSup.mpr ⟨z,hU z⟩
  apply WP.Geometry.SectionConormal.BaseChange.isIso_of_scheme_restrictions w U hCover
  intro z
  have hSource := hIso z
  unfold actualMarkedLinePullSection at hSource
  let _ := hSource
  have hPull : IsIso ((Scheme.Modules.pullback (U z).ι).map w) :=
    IsIso.of_isIso_comp_left (unitPullbackIso (U z).ι).inv _
  exact (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback (U z).ι) w).mpr hPull

end WP.AlgebraicGeometry.MarkedCurves
