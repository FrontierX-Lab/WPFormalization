import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalPointedPrestable
import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalFieldContractionQuotient
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalMarkedContractionFieldGeometry
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionMarkedAutomorphism

/-! Actual stability of the entire original universally marked curve, including the attached-node case. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
  {g : ℕ} (F : StableMarkedCurveFamily S g 0)

private abbrev C := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev W := pullback (p F) (p F)
private abbrev σ := pullback.diagonal (p F)
private abbrev q := pullback.snd (p F) (p F)
private abbrev c := stableUnpointedUniversalDiagonalProj_toProduct F
private abbrev Q := stableUnpointedUniversalDiagonalProj_toNewPoint F
private abbrev mark := stableUnpointedUniversalCanonicalMark F
private abbrev hσ := pullback.diagonal_snd (p F)
private abbrev hs := stableUnpointedUniversalCanonicalMark_section F

local instance actualUniversalStableProper : IsProper (p F) := F.prestable.proper
local instance actualUniversalStableOriginalNoetherian : IsLocallyNoetherian (C F) :=
  LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance actualUniversalStableProductNoetherian : IsLocallyNoetherian (W F) :=
  LocallyOfFiniteType.isLocallyNoetherian (q F)
local instance actualUniversalStableOriginalSeparated : (C F).IsSeparated := by
  constructor
  have h : IsSeparated (p F ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h
local instance actualUniversalStableProductSeparated : (W F).IsSeparated := by
  constructor
  have h : IsSeparated (q F ≫ terminal.from (C F)) := inferInstance
  rwa [terminal.comp_from] at h

variable {K : Type} [Field K] (t : Spec (CommRingCat.of K) ⟶ C F)

private abbrev k₀ := IsLocalRing.closedPoint K
private abbrev cF := actualContractionBaseChange (c F) (q F) t
private abbrev t₀ := actualContractionOriginalFieldMark (q F) (σ F) (hσ F) t
private abbrev t₁ := actualContractionOriginalFieldMark (Q F) (mark F) (hs F) t
private abbrev p₀ := pullback.snd (q F) t
private abbrev p₁ := pullback.snd (Q F) t
private abbrev OldAut := MarkedFamilyIso (p₀ F t) (p₀ F t) (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
private abbrev NewAut := MarkedFamilyIso (cF F t ≫ p₀ F t) (cF F t ≫ p₀ F t)
  (fun _ : Fin 1 => t₁ F t) (fun _ => t₁ F t)

private theorem whole_original_field_chart :
    ActualMarkedContractionChartAt (q F) (σ F) (mark F) (t k₀) := by
  let G := cartesianStableFamily F (p F)
  let : Flat (q F) := G.prestable.flat
  exact actualMarkedContraction_chartAt (q F) (σ F) (hσ F) (mark F)
    (stableUnpointedUniversalCanonicalMark_contracts F)
    (fun K _ v => (G.prestable.geometricFibres K v).nodal)
    (stableUnpointedUniversalDiagonal_lineNeighbourhood_exists F)
    (stableUnpointedUniversalCanonicalMark_restrict F) (t k₀)

private theorem whole_original_field_contraction_point :
    cF F t (t₁ F t k₀) = t₀ F t k₀ := by
  suffices t₁ F t ≫ cF F t = t₀ F t from
    congrArg (fun m : Spec (CommRingCat.of K) ⟶ pullback (q F) t => m k₀) this
  have h₀ : t₀ F t ≫ pullback.fst (q F) t = t ≫ σ F := pullback.lift_fst _ _ _
  have h₁ : t₁ F t ≫ pullback.fst (c F ≫ q F) t = t ≫ mark F := pullback.lift_fst _ _ _
  have h₀' : t₀ F t ≫ pullback.snd (q F) t = 𝟙 _ := pullback.lift_snd _ _ _
  have h₁' : t₁ F t ≫ pullback.snd (c F ≫ q F) t = 𝟙 _ := pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, actualContractionBaseChange_fst, ← Category.assoc (t₁ F t),
      h₁, Category.assoc, stableUnpointedUniversalCanonicalMark_contracts, h₀]
  · rw [Category.assoc, actualContractionBaseChange_snd, h₁', h₀']

private theorem whole_original_field_contraction_inj_off_mark :
    Set.InjOn (cF F t) ((cF F t) ⁻¹' ({t₀ F t k₀} : Set (↥(pullback (q F) t))))ᶜ := by
  intro x hx y _ h
  exact actualIdealDualContraction_fibre_eq_off_support (σ F).ker (q F) t x y h
    (fun hu => hx ((actualContractionOriginalFieldMark_mem_support_iff (q F) (σ F) (hσ F) t
      (cF F t x)).mp hu))

private theorem whole_original_field_contraction_punctured_isIso :
    IsIso (cF F t ∣_ actualContractionOldMarkComplement (p₀ F t) (t₀ F t) (pullback.lift_snd _ _ _)) := by
  have hU : pullback.fst (q F) t ⁻¹ᵁ markingSupportComplement (σ F).ker =
      actualContractionOldMarkComplement (p₀ F t) (t₀ F t) (pullback.lift_snd _ _ _) := by
    ext x
    change (pullback.fst (q F) t x ∉ ((σ F).ker.support : Set (W F))) ↔ x ∉ Set.range (t₀ F t)
    rw [(actualContractionOriginalFieldMark_mem_support_iff (q F) (σ F) (hσ F) t x),
      Set.range_eq_singleton (fun y => congrArg (t₀ F t) (Subsingleton.elim y k₀))]
    rfl
  rw [← hU]
  exact actualIdealDualContraction_fieldComplement_isIso (σ F).ker (q F) t

/-- The exact original geometric expanded fibre has finite marked
automorphisms. In the nodal case they inject into the original stable
fibre automorphisms through the genuine forgetful contraction. -/
theorem stableUnpointedUniversalPointedPrestable_geometricStability :
    HasFiniteGeometricAutomorphisms (stableUnpointedUniversalPointedPrestableFamily F) := by
  intro K _ _ t
  let P := stableUnpointedUniversalPointedPrestableFamily F
  let G := cartesianStableFamily F (p F)
  have hOld : Finite (OldAut F t) := by
    have h := G.stable K t
    have hm : fibreMarks G.prestable t = fun i : Fin 0 => Fin.elim0 i := funext fun i => Fin.elim0 i
    rw [hm] at h
    exact h
  let : IsProper (Q F) := stableUnpointedUniversalDiagonalProj_toNewPoint_isProper F
  let : IsProper (p₁ F t) := inferInstance
  let : GeometricallyReduced (Q F) := stableUnpointedUniversalMarkedProjection_geometricallyReduced F
  let : IsReduced (pullback (c F ≫ q F) t) :=
    GeometricallyReduced.geometrically_isReduced t _ _ (IsPullback.of_hasPullback (Q F) t)
  have hp : cF F t ≫ p₀ F t = p₁ F t := actualContractionBaseChange_snd (c F) (q F) t
  let : IsProper (cF F t ≫ p₀ F t) := hp.symm ▸ inferInstanceAs (IsProper (p₁ F t))
  have hGeometry := actualCanonicalMarkedContraction_fieldGeometry (q F) (σ F) (hσ F) (mark F)
    (stableUnpointedUniversalCanonicalMark_contracts F) t (whole_original_field_chart F t)
  have hz := whole_original_field_contraction_point F t
  have hFinite : Finite (NewAut F t) := by
    apply actualContraction_finite_markedAutomorphism (cF F t) (p₀ F t) (t₁ F t)
      (stableUnpointedUniversalFieldContraction_isQuotientMap F t)
      (stableUnpointedUniversalFieldContraction_app_isIso F t) _ _ hOld
    · intro e x y h
      rcases hGeometry with hInj | hLine
      · rw [hInj h]
      · let L : ActualCanonicalExceptionalLine (cF F t) (t₀ F t) (t₁ F t) := Classical.choice hLine
        let e₀ := Scheme.homeoOfIso e.iso
        have he₀ : e₀ (t₁ F t k₀) = t₁ F t k₀ :=
          congrArg (fun v : Spec (CommRingCat.of K) ⟶ pullback (Q F) t => v k₀) (e.marks 0)
        have ht₀ : t₀ F t ≫ p₀ F t = 𝟙 _ := pullback.lift_snd _ _ _
        let : IsClosedImmersion (t₀ F t) := isClosedImmersion_of_comp_eq_id (p₀ F t) (t₀ F t) ht₀
        have hRange : Set.range (t₀ F t) = {t₀ F t k₀} :=
          Set.range_eq_singleton (fun y => congrArg (t₀ F t) (Subsingleton.elim y k₀))
        have hClosed : IsClosed ((cF F t) ⁻¹' ({t₀ F t k₀} : Set (↥(pullback (q F) t)))) := by
          rw [← hRange]
          exact (t₀ F t).isClosedEmbedding.isClosed_range.preimage (cF F t).continuous
        let V : Set (↥(pullback (c F ≫ q F) t)) := (cF F t) ⁻¹' {cF F t (t₁ F t k₀)}
        have hV : V = (cF F t) ⁻¹' {t₀ F t k₀} :=
          congrArg (fun z : ↥(pullback (q F) t) => (cF F t) ⁻¹' ({z} : Set _)) hz
        have hClosed' : IsClosed V := hV.symm ▸ hClosed
        have hIrr : IsIrreducible V := hV.symm ▸ L.irreducible
        have hInt : t₁ F t k₀ ∈ interior V := hV.symm ▸ L.interiorMark
        have hInj : Set.InjOn (cF F t) Vᶜ :=
          hV.symm ▸ whole_original_field_contraction_inj_off_mark F t
        exact actualMarkedHomeomorph_preserves_contractionFibres (cF F t) (t₁ F t k₀) e₀ he₀
          hClosed' hIrr hInt hInj x y h
    · intro e he
      rcases hGeometry with hInj | hLine
      · exact actualContraction_rigid_of_injective (cF F t) (p₀ F t) hInj e.iso he
      · let L : ActualCanonicalExceptionalLine (cF F t) (t₀ F t) (t₁ F t) := Classical.choice hLine
        let ht₀ : t₀ F t ≫ p₀ F t = 𝟙 _ := pullback.lift_snd _ _ _
        let : IsIso (cF F t ∣_ actualContractionOldMarkComplement (p₀ F t) (t₀ F t) ht₀) :=
          whole_original_field_contraction_punctured_isIso F t
        have hRange : Set.range (t₀ F t) = {t₀ F t k₀} :=
          Set.range_eq_singleton (fun y => congrArg (t₀ F t) (Subsingleton.elim y k₀))
        apply actualContraction_rigid_of_exceptionalProjectiveLine (cF F t) (p₀ F t) (t₀ F t) ht₀
          L.cartesian L.r L.hr e.iso he
        · rw [L.mark]
          exact e.marks 0
        · change _ ∈ closure ((cF F t) ⁻¹' (Set.range (t₀ F t))ᶜ)
          rw [hRange]
          exact L.zeroAttachment
        · change _ ∈ closure ((cF F t) ⁻¹' (Set.range (t₀ F t))ᶜ)
          rw [hRange]
          exact L.infinityAttachment
  change Finite (MarkedFamilyIso (p₁ F t) (p₁ F t) (fibreMarks P t) (fibreMarks P t))
  have hMarks : fibreMarks P t = fun _ => t₁ F t := by
    funext i
    rfl
  rw [hMarks, ← hp]
  exact hFinite

/-- The proper actual universal marked curve on the entire original point
base is a one-pointed stable family of the original genus. -/
def stableUnpointedUniversalStableMarkedFamily :
    StableMarkedCurveFamily (C F) g 1 :=
  ⟨stableUnpointedUniversalPointedPrestableFamily F, stableUnpointedUniversalPointedPrestable_geometricStability F⟩

end WP.AlgebraicGeometry.MarkedCurves
