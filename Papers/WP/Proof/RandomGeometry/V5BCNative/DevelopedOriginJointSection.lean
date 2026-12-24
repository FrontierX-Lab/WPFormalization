import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginSection
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginWidthBorel
import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Group
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteWPAreaLaw.Kernel

/-! The canonical nearest-origin representative is jointly Borel in the
actual strict finite tree and its point. All comparisons are over the
original countable words of leaf-fold generators. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC
open Common CodeCoordinates WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Task2.CriticalMoving.Joint

local instance instMeasurableSpaceSpecialLinearGroupFinOfNatNatReal_wPFormalization_1 : MeasurableSpace SL(2, ℝ) := borel SL(2, ℝ)
local instance instBorelSpaceSpecialLinearGroupFinOfNatNatReal_wPFormalization_1 : BorelSpace SL(2, ℝ) := ⟨rfl⟩

private abbrev oldDeck (t : StrictFiniteTree 0) (R : FiniteRealization t.val) :=
  actualGroup R.geometry.atlas R.geometry.holonomy

private def originalWord (w : FreeGroup ℕ) (t : StrictFiniteTree 0) : PSL2 :=
  FreeGroup.lift (generatorTable (.inl t.val)) w

private theorem originalWord_range (t : StrictFiniteTree 0) (R : FiniteRealization t.val) :
    range (fun w => originalWord w t) = (Deck (oldDeck t R) : Set PSL2) := by
  change range (FreeGroup.lift (generatorTable (.inl t.val))) =
    (holonomyGroup R.geometry.atlas : Set PSL2)
  rw [actual_holonomyGroup_eq_table R.geometry.atlas, ← FreeGroup.range_lift_eq_closure]
  rfl

private theorem measurable_originalWord (w : FreeGroup ℕ) : Measurable (originalWord w) :=
  (GeneratorBorel.measurable_word w).comp
    (measurable_pi_iff.mpr (fun n => (measurable_generatorTable n).comp
      (measurable_inl.comp measurable_subtype_coe)))

/-- The countable enumeration of original leaf-fold words used by the
canonical section, kept on its original finite code. -/
abbrev finiteOriginDeckWord (w : FreeGroup ℕ) (t : StrictFiniteTree 0) : PSL2 :=
  originalWord w t

theorem measurable_finiteOriginDeckWord (w : FreeGroup ℕ) :
    Measurable (finiteOriginDeckWord w) := measurable_originalWord w

/-- The actual enumeration ranges over precisely the original deck group
of the same finite realization. -/
theorem finiteOriginDeckWord_range (t : StrictFiniteTree 0) (R : FiniteRealization t.val) :
    range (fun w => finiteOriginDeckWord w t) =
      (Deck (actualGroup R.geometry.atlas R.geometry.holonomy) : Set PSL2) :=
  originalWord_range t R

private def actualSectionSet (F : ClassicalFiniteGeometrySource) : Set (StrictFiniteTree 0 × ℍ) :=
  {x | x.2 ∈ originSectionRegion (F.realize x.1).cusps.lift.group
      (finiteOriginUnitFrame x.1 (F.realize x.1))}

private theorem measurableSet_actualSectionSet (F : ClassicalFiniteGeometrySource) :
    MeasurableSet (actualSectionSet F) := by
  let A := StrictFiniteTree 0 × ℍ
  let P (t : StrictFiniteTree 0) := finiteOriginUnitFrame t (F.realize t)
  let base (p : A) := (P p.1)⁻¹ • p.2
  let site (w : FreeGroup ℕ) (p : A) := (P p.1)⁻¹ • (originalWord w p.1 • p.2)
  have hFrame : Measurable (fun p : A => (P p.1)⁻¹) :=
    ((measurable_finiteOriginUnitFrame F).inv).comp measurable_fst
  have hBase : Measurable base := hFrame.smul measurable_snd
  have hSite (w : FreeGroup ℕ) : Measurable (site w) :=
    hFrame.smul (((measurable_originalWord w).comp measurable_fst).smul measurable_snd)
  let E : Set A := {x | (base x).re ∈ Ico (0 : ℝ) 1 ∧
    (∀ w, (site w x).im ≤ (base x).im) ∧
    (∀ w, (site w x).re ∈ Ico (0 : ℝ) 1 →
      (site w x).im = (base x).im → (base x).re ≤ (site w x).re)}
  have hE : MeasurableSet E := measurableSet_originSectionComparisons base hBase site hSite
  have hEq : actualSectionSet F = E := by
    ext x
    let R := F.realize x.1
    let G := oldDeck x.1 R
    let l := R.cusps.lift
    have hSites (w : FreeGroup ℕ) :
        ∃ b : l.group, site w x = (P x.1)⁻¹ • (b • x.2) := by
      have hw : originalWord w x.1 ∈ Deck G := by
        change originalWord w x.1 ∈ (Deck (oldDeck x.1 R) : Set PSL2)
        rw [← originalWord_range x.1 R]
        exact mem_range_self w
      let a : Deck G := ⟨originalWord w x.1,hw⟩
      let b := l.equivalence.symm a
      refine ⟨b,?_⟩
      have he : (l.equivalence b : PSL2) = originalWord w x.1 :=
        congrArg Subtype.val (l.equivalence.apply_symm_apply a)
      have h : originalWord w x.1 • x.2 = (b : SL(2, ℝ)) • x.2 := by
        rw [← he]
        exact lift_action G l b x.2
      exact congrArg (fun q : ℍ => (P x.1)⁻¹ • q) h
    have hEvery (b : l.group) :
        ∃ w : FreeGroup ℕ, site w x = (P x.1)⁻¹ • (b • x.2) := by
      have hb : ((l.equivalence b : Deck G) : PSL2) ∈ range (fun w => originalWord w x.1) := by
        rw [originalWord_range x.1 R]
        exact (l.equivalence b).property
      obtain ⟨w,hw⟩ := hb
      refine ⟨w,?_⟩
      exact congrArg (fun q : ℍ => (P x.1)⁻¹ • q)
        ((congrArg (fun g : PSL2 => g • x.2) hw).trans (lift_action G l b x.2))
    constructor
    · rintro ⟨hRange,hMax,hTie⟩
      refine ⟨hRange,fun w => ?_,fun w hR hI => ?_⟩
      · obtain ⟨a,ha⟩ := hSites w
        rw [ha]
        exact hMax a
      · obtain ⟨a,ha⟩ := hSites w
        rw [ha] at hR hI ⊢
        exact hTie a hR hI
    · rintro ⟨hRange,hMax,hTie⟩
      refine ⟨hRange,fun a => ?_,fun a hR hI => ?_⟩
      · obtain ⟨w,hw⟩ := hEvery a
        rw [← hw]
        exact hMax w
      · obtain ⟨w,hw⟩ := hEvery a
        rw [← hw] at hR hI ⊢
        exact hTie w hR hI
  rwa [hEq]

/-- Borel membership in the original height-selected domain, with both
the strict finite tree and the physical point varying. -/
theorem measurableSet_finiteOriginSectionRegion (F : ClassicalFiniteGeometrySource) :
    MeasurableSet {x : StrictFiniteTree 0 × ℍ |
      x.2 ∈ originSectionRegion (F.realize x.1).cusps.lift.group
        (finiteOriginUnitFrame x.1 (F.realize x.1))} := measurableSet_actualSectionSet F

private theorem exists_finiteOriginLift (F : ClassicalFiniteGeometrySource)
    (x : StrictFiniteTree 0 × ℍ) :
    ∃ z : ℍ, (x.1,z) ∈ actualSectionSet F ∧
      projection (oldDeck x.1 (F.realize x.1)) z =
        projection (oldDeck x.1 (F.realize x.1)) x.2 := by
  let R := F.realize x.1
  let := R.cusps.discrete
  let := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive x.1 R
  obtain ⟨a,ha⟩ := exists_originSectionRegion_lift R.cusps.lift.group
    (finiteOriginUnitFrame x.1 R) p hp hForm x.2
  refine ⟨a • x.2,ha,?_⟩
  change projection (oldDeck x.1 R) ((a : SL(2, ℝ)) • x.2) = _
  rw [← lift_action (oldDeck x.1 R) R.cusps.lift a x.2]
  exact projection_smul (oldDeck x.1 R) (R.cusps.lift.equivalence a) x.2

/-- The original nearest-origin lift of the unframed physical point in the
actual strict finite tree's root-anchored period. -/
def finiteOriginLift (F : ClassicalFiniteGeometrySource) (x : StrictFiniteTree 0 × ℍ) : ℍ :=
  (exists_finiteOriginLift F x).choose

theorem projection_finiteOriginLift (F : ClassicalFiniteGeometrySource)
    (x : StrictFiniteTree 0 × ℍ) :
    projection (finiteCofiniteGroup F x.1).val (finiteOriginLift F x) =
      projection (finiteCofiniteGroup F x.1).val x.2 :=
  (exists_finiteOriginLift F x).choose_spec.2

private theorem finiteOriginLift_eq_of_mem (F : ClassicalFiniteGeometrySource)
    (x : StrictFiniteTree 0 × ℍ) {z : ℍ} (hz : (x.1,z) ∈ actualSectionSet F)
    (hProj : projection (oldDeck x.1 (F.realize x.1)) z =
      projection (oldDeck x.1 (F.realize x.1)) x.2) :
    finiteOriginLift F x = z := by
  let R := F.realize x.1
  let G := oldDeck x.1 R
  apply originSectionRegion_injOn R.cusps.lift.group (finiteOriginUnitFrame x.1 R)
    (exists_finiteOriginLift F x).choose_spec.1 hz
  apply (liftForward_bijective G R.cusps.lift).injective
  exact (projection_finiteOriginLift F x).trans hProj.symm

theorem finiteOriginLift_mem_originSection (F : ClassicalFiniteGeometrySource)
    (x : StrictFiniteTree 0 × ℍ) :
    finiteOriginLift F x ∈ originSectionRegion (F.realize x.1).cusps.lift.group
      (finiteOriginUnitFrame x.1 (F.realize x.1)) :=
  (exists_finiteOriginLift F x).choose_spec.1

theorem finiteOriginLift_eq_of_mem_originSection (F : ClassicalFiniteGeometrySource)
    (x : StrictFiniteTree 0 × ℍ) {z : ℍ}
    (hz : z ∈ originSectionRegion (F.realize x.1).cusps.lift.group
      (finiteOriginUnitFrame x.1 (F.realize x.1)))
    (hProj : projection (finiteCofiniteGroup F x.1).val z =
      projection (finiteCofiniteGroup F x.1).val x.2) :
    finiteOriginLift F x = z :=
  finiteOriginLift_eq_of_mem F x hz hProj

/-- Joint measurability on the concrete input tree and any original area
representative, valid for the very same original physical deck orbit. -/
theorem measurable_finiteOriginLift (F : ClassicalFiniteGeometrySource) :
    Measurable (finiteOriginLift F) := by
  let W (w : FreeGroup ℕ) (x : StrictFiniteTree 0 × ℍ) := originalWord w x.1 • x.2
  have hW (w : FreeGroup ℕ) : Measurable (W w) :=
    ((measurable_originalWord w).comp measurable_fst).smul measurable_snd
  intro s hs
  have hSet : finiteOriginLift F ⁻¹' s =
      ⋃ w : FreeGroup ℕ, {x | (x.1,W w x) ∈ actualSectionSet F} ∩ W w ⁻¹' s := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      let R := F.realize x.1
      let G := oldDeck x.1 R
      obtain ⟨a,ha⟩ := (projection_eq_iff G x.2 (finiteOriginLift F x)).mp
        (projection_finiteOriginLift F x).symm
      have ha' : (a : PSL2) ∈ range (fun w => originalWord w x.1) := by
        rw [originalWord_range x.1 R]
        exact a.property
      obtain ⟨w,hw⟩ := ha'
      have hW' : W w x = finiteOriginLift F x := by
        change originalWord w x.1 • x.2 = _
        change originalWord w x.1 = (a : PSL2) at hw
        rw [hw]
        exact ha
      refine ⟨w,?_⟩
      change (x.1,W w x) ∈ actualSectionSet F ∧ W w x ∈ s
      rw [hW']
      exact ⟨(exists_finiteOriginLift F x).choose_spec.1,hx⟩
    · rintro ⟨w,hx,hWmem⟩
      have hw : originalWord w x.1 ∈ Deck (oldDeck x.1 (F.realize x.1)) := by
        change originalWord w x.1 ∈ (Deck (oldDeck x.1 (F.realize x.1)) : Set PSL2)
        rw [← originalWord_range x.1 (F.realize x.1)]
        exact mem_range_self w
      have hProj := projection_smul (oldDeck x.1 (F.realize x.1))
        ⟨originalWord w x.1,hw⟩ x.2
      change finiteOriginLift F x ∈ s
      rw [finiteOriginLift_eq_of_mem F x hx hProj]
      exact hWmem
  rw [hSet]
  exact MeasurableSet.iUnion (fun w =>
    ((measurable_fst.prodMk (hW w)) (measurableSet_actualSectionSet F)).inter (hW w hs))

/-- The horizontal coordinate in the original root-period frame is jointly
Borel on the actual strict finite tree and the original physical point. -/
theorem measurable_finiteOriginLiftAbscissa (F : ClassicalFiniteGeometrySource) :
    Measurable (fun x : StrictFiniteTree 0 × ℍ =>
      (((finiteOriginUnitFrame x.1 (F.realize x.1))⁻¹) • finiteOriginLift F x).re) :=
  UpperHalfPlane.continuous_re.measurable.comp
    (((measurable_finiteOriginUnitFrame F).inv.comp measurable_fst).smul (measurable_finiteOriginLift F))

end WP.V5.Brownian.BC
