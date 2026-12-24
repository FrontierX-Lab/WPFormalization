import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangentCharts
import Papers.WP.Proof.AlgebraicGeometry.StableOpenCoverLocalProperties

/-! The universal one-pointed family over the smooth locus of an actual unpointed stable family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

private def withSinglePrestableMark {S : Scheme.{0}} {g : ℕ}
    (F : PointedPrestableFamily S g 0) (s : S ⟶ F.curve)
    (hs : s ≫ F.projection = 𝟙 S) (N : SmoothSectionNeighbourhood F.projection s) :
    PointedPrestableFamily S g 1 where
  curve := F.curve
  projection := F.projection
  proper := F.proper
  flat := F.flat
  lfp := F.lfp
  connected := F.connected
  reduced := F.reduced
  geometricFibres := F.geometricFibres
  marks := fun _ => s
  section_eq := fun _ => hs
  disjoint := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  smoothMarks := fun _ => N

private def withSingleStableMark {S : Scheme.{0}} {g : ℕ}
    (F : StableMarkedCurveFamily S g 0) (s : S ⟶ F.prestable.curve)
    (hs : s ≫ F.prestable.projection = 𝟙 S)
    (N : SmoothSectionNeighbourhood F.prestable.projection s) :
    StableMarkedCurveFamily S g 1 where
  prestable := withSinglePrestableMark F.prestable s hs N
  stable K _ _ y := by
    let P := withSinglePrestableMark F.prestable s hs N
    let q := pullback.snd F.prestable.projection y
    let A := MarkedFamilyIso q q (fibreMarks P y) (fibreMarks P y)
    let B := MarkedFamilyIso q q (fibreMarks F.prestable y) (fibreMarks F.prestable y)
    let forget : A → B := fun e => ⟨e.iso, e.hom_over, fun j => Fin.elim0 j⟩
    have hfinite : Finite B := F.stable K y
    have hfun : Function.Injective forget := fun _ _ h =>
      MarkedFamilyIso.ext_iso (congrArg (fun a : B => a.iso) h)
    exact Finite.of_injective forget hfun

variable {S : Scheme.{0}} {g : ℕ} (F : StableMarkedCurveFamily S g 0)

/-- The canonical relative smooth locus of the actual unpointed family. -/
def stableUnpointedSmoothOpen : F.prestable.curve.Opens :=
  letI := F.prestable.lfp
  F.prestable.projection.smoothLocus

/-- The open subfamily where an extra point may be marked without changing the curve. -/
abbrev StableUnpointedSmoothLocus := (stableUnpointedSmoothOpen F).toScheme

/-- Projection of the actual smooth-point base to the original family base. -/
def stableUnpointedSmoothProjection : StableUnpointedSmoothLocus F ⟶ S :=
  (stableUnpointedSmoothOpen F).ι ≫ F.prestable.projection

instance : Smooth (stableUnpointedSmoothProjection F) := by
  let := F.prestable.lfp
  exact smoothLocus_openRestriction_smooth F.prestable.projection

/-- The tautological new mark on the literal pulled-back original curve. -/
def stableUnpointedUniversalMark :
    StableUnpointedSmoothLocus F ⟶ pullback F.prestable.projection (stableUnpointedSmoothProjection F) :=
  pullback.lift (stableUnpointedSmoothOpen F).ι (𝟙 _) (Category.id_comp _).symm

@[reassoc]
theorem stableUnpointedUniversalMark_intoCurve :
    stableUnpointedUniversalMark F ≫
      pullback.fst F.prestable.projection (stableUnpointedSmoothProjection F) =
        (stableUnpointedSmoothOpen F).ι :=
  pullback.lift_fst _ _ _

/-- The Cartesian square of two smooth points forms an actual open chart
of the original curve pulled to the smooth-point base. -/
def stableUnpointedSmoothDiagonalChart :
    pullback (stableUnpointedSmoothProjection F) (stableUnpointedSmoothProjection F) ⟶
      pullback F.prestable.projection (stableUnpointedSmoothProjection F) :=
  pullback.lift (pullback.fst _ _ ≫ (stableUnpointedSmoothOpen F).ι) (pullback.snd _ _)
    (by rw [Category.assoc]; exact pullback.condition)

@[reassoc]
private theorem stableUnpointedSmoothDiagonalChart_fst :
    stableUnpointedSmoothDiagonalChart F ≫
      pullback.fst F.prestable.projection (stableUnpointedSmoothProjection F) =
      pullback.fst _ _ ≫ (stableUnpointedSmoothOpen F).ι :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem stableUnpointedSmoothDiagonalChart_snd :
    stableUnpointedSmoothDiagonalChart F ≫
      pullback.snd F.prestable.projection (stableUnpointedSmoothProjection F) =
      pullback.snd _ _ :=
  pullback.lift_snd _ _ _

instance : IsOpenImmersion (stableUnpointedSmoothDiagonalChart F) := by
  let p := F.prestable.projection
  let u := (stableUnpointedSmoothOpen F).ι
  let q := stableUnpointedSmoothProjection F
  let z := stableUnpointedSmoothDiagonalChart F
  have h₁ : z ≫ pullback.fst p q = pullback.fst q q ≫ u :=
    stableUnpointedSmoothDiagonalChart_fst F
  have h₂ : z ≫ pullback.snd p q = pullback.snd q q :=
    stableUnpointedSmoothDiagonalChart_snd F
  have hsq : IsPullback (pullback.fst q q) (z ≫ pullback.snd p q) (u ≫ p) q := by
    rw [h₂]
    exact IsPullback.of_hasPullback q q
  have hchart : IsPullback (pullback.fst q q) z u (pullback.fst p q) :=
    IsPullback.of_bot hsq h₁.symm (IsPullback.of_hasPullback p q)
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hchart inferInstance

/-- The universal new mark is literally the diagonal in its actual smooth curve chart. -/
theorem stableUnpointedSmoothDiagonal_isMark :
    pullback.diagonal (stableUnpointedSmoothProjection F) ≫ stableUnpointedSmoothDiagonalChart F =
      stableUnpointedUniversalMark F := by
  apply pullback.hom_ext
  · simp only [Category.assoc, stableUnpointedSmoothDiagonalChart_fst,
      pullback.diagonal_fst_assoc, stableUnpointedUniversalMark_intoCurve]
  · simp only [Category.assoc, stableUnpointedSmoothDiagonalChart_snd, pullback.diagonal_snd]
    exact (pullback.lift_snd _ _ _).symm

/-- The literal universal curve over smooth points of the original unpointed
family with its tautological single mark. Stability follows by forgetting
the new mark in each geometric fibre automorphism. -/
def stableUnpointedUniversalSmoothMarkedFamily :
    StableMarkedCurveFamily (StableUnpointedSmoothLocus F) g 1 := by
  let q := stableUnpointedSmoothProjection F
  have hq : Smooth q := inferInstanceAs (Smooth (stableUnpointedSmoothProjection F))
  let s := stableUnpointedUniversalMark F
  let z := stableUnpointedSmoothDiagonalChart F
  let G := cartesianStableFamily F q
  have hsec : s ≫ G.prestable.projection = 𝟙 _ := pullback.lift_snd _ _ _
  have hz : Smooth (z ≫ G.prestable.projection) := by
    rw [show z ≫ G.prestable.projection = pullback.snd q q from
      stableUnpointedSmoothDiagonalChart_snd F]
    infer_instance
  let N : SmoothSectionNeighbourhood G.prestable.projection s :=
    { U := pullback q q
      j := z
      open_j := inferInstance
      sectionLift := pullback.diagonal q
      factor := stableUnpointedSmoothDiagonal_isMark F
      smooth := hz }
  exact withSingleStableMark G s hsec N

/-- The scheme in the universal smooth-point family is the actual
Cartesian pullback, and its unique mark is the tautological section. -/
theorem stableUnpointedUniversalSmoothMarkedFamily_curve :
    (stableUnpointedUniversalSmoothMarkedFamily F).prestable.curve =
      pullback F.prestable.projection (stableUnpointedSmoothProjection F) :=
  rfl

/-- A test-scheme point of the original curve whose image lies in the
relative smooth locus factors uniquely through the smooth-point base,
with its given base map. -/
theorem stableUnpointedSmoothMark_factors {T : Scheme.{0}} (f : T ⟶ S)
    (m : T ⟶ F.prestable.curve) (hf : m ≫ F.prestable.projection = f)
    (h : ∀ t, m t ∈ stableUnpointedSmoothOpen F) :
    ∃! a : T ⟶ StableUnpointedSmoothLocus F,
      a ≫ (stableUnpointedSmoothOpen F).ι = m ∧ a ≫ stableUnpointedSmoothProjection F = f := by
  let i := (stableUnpointedSmoothOpen F).ι
  have hr : Set.range m ⊆ Set.range i := by
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨m t, h t⟩, rfl⟩
  let a := IsOpenImmersion.lift i m hr
  have ha : a ≫ i = m := IsOpenImmersion.lift_fac _ _ _
  refine ⟨a, ⟨ha, ?_⟩, ?_⟩
  · change a ≫ i ≫ F.prestable.projection = f
    rw [← Category.assoc, ha, hf]
  · intro b hb
    exact (cancel_mono i).mp (hb.1.trans ha.symm)

/-- Pulling back the actual smooth-point family along a test scheme yields
the original unpointed pullback as its underlying curve. -/
def stableUnpointedUniversalSmoothMarkedCurveIso {T : Scheme.{0}}
    (a : T ⟶ StableUnpointedSmoothLocus F) :
    (cartesianStableFamily (stableUnpointedUniversalSmoothMarkedFamily F) a).prestable.curve ≅
      pullback F.prestable.projection (a ≫ stableUnpointedSmoothProjection F) :=
  iteratedPullbackIso F.prestable.projection (stableUnpointedSmoothProjection F) a

/-- The mark of that pulled-back family is the actual point selected by the
test-scheme map, on the unchanged Cartesian curve. -/
theorem stableUnpointedUniversalSmoothMarkedCurveIso_mark {T : Scheme.{0}}
    (a : T ⟶ StableUnpointedSmoothLocus F) :
    (cartesianStableFamily (stableUnpointedUniversalSmoothMarkedFamily F) a).prestable.marks 0 ≫
      (stableUnpointedUniversalSmoothMarkedCurveIso F a).hom =
        pullback.lift (a ≫ (stableUnpointedSmoothOpen F).ι) (𝟙 T)
          (by simp only [Category.assoc, Category.id_comp, stableUnpointedSmoothProjection]) := by
  let Q := stableUnpointedUniversalSmoothMarkedFamily F
  let q := stableUnpointedSmoothProjection F
  let p := F.prestable.projection
  let τ := (cartesianStableFamily Q a).prestable.marks 0
  have h₁ : τ ≫ pullback.fst (pullback.snd p q) a = a ≫ stableUnpointedUniversalMark F :=
    cartesianMarks_fst Q.prestable.projection a Q.prestable.marks Q.prestable.section_eq 0
  have h₂ : τ ≫ pullback.snd (pullback.snd p q) a = 𝟙 _ :=
    (cartesianStableFamily Q a).prestable.section_eq 0
  apply pullback.hom_ext
  · change (τ ≫ (iteratedPullbackIso p q a).hom) ≫ pullback.fst p (a ≫ q) = _
    rw [Category.assoc, iteratedPullbackIso_fst, ← Category.assoc, h₁, Category.assoc,
      stableUnpointedUniversalMark_intoCurve]
    exact (pullback.lift_fst _ _ _).symm
  · change (τ ≫ (iteratedPullbackIso p q a).hom) ≫ pullback.snd p (a ≫ q) = _
    rw [Category.assoc, iteratedPullbackIso_snd, h₂]
    exact (pullback.lift_snd _ _ _).symm

/-- On the actual smooth-point base, the universal marked cotangent is the
diagonal conormal of the original relative smooth curve. -/
def stableUnpointedUniversalSmoothCotangentIso :
    markedCotangent (stableUnpointedUniversalSmoothMarkedFamily F) 0 ≅
      conormal (pullback.diagonal (stableUnpointedSmoothProjection F)) :=
  stableMarkedCotangent_openChartIso (stableUnpointedUniversalSmoothMarkedFamily F) 0
    (stableUnpointedSmoothDiagonalChart F) _ (stableUnpointedSmoothDiagonal_isMark F)

end WP.AlgebraicGeometry.MarkedCurves
