import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePrincipalCut
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSectionEvaluation

/-! The geometric split points of a finite zero scheme and their
homogeneous evaluations in chosen original local frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ pt K) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    [IsAlgClosed K] {Y : Scheme.{0}} [Finite ↥Y] (f : Y ⟶ X)
    [LocallyOfFiniteType (f ≫ q)] (hO : iSup O = ⊤)
local notation "Grade" => actualZariskiLinePowerSections O u
local notation "A" => actualAffineSectionRing q O u

abbrev point (y : Y) := finiteReducedScheme_rationalPoint (f ≫ q) y ≫ f

theorem point_ground (y : Y) : point q f y ≫ q = 𝟙 _ := by
  rw [point, Category.assoc, finiteReducedScheme_rationalPoint_ground]

theorem point_value (y : Y) (z : pt K) : point q f y z = f y := by
  rw [point, Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply]

include hO in
theorem frame_at (y : Y) : ∃ i, ⊤ ≤ point q f y ⁻¹ᵁ W O i := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top (f y))
  refine ⟨i, fun z _ => ?_⟩
  change point q f y z ∈ W O i
  rw [point_value]
  exact ⟨trivial, hi⟩

def atPoint (y : Y) : A →ₐ[K] K :=
  eval q O u (point q f y) (frame_at q O f hO y).choose_spec (point_ground q f y)

theorem nonzero (hu : ∀ i j, IsUnit (u i j)) (y : Y) {d : ℕ} (s : Grade d) :
    atPoint q O u f hO y (actualAffineSectionRing_gradeInclusion q O u d s) ≠ 0 ↔
      f y ∈ actualZariskiLinePowerSections_nonvanishing O u s := by
  rw [atPoint, eval_of, actualLinePowerRationalFrameEvaluation_ne_zero_iff _ _ _ _ hu]
  change point q f y (IsLocalRing.closedPoint K) ∈
    actualZariskiLinePowerSections_nonvanishing O u s ↔ _
  rw [point_value]

theorem vanishes (hu : ∀ i j, IsUnit (u i j)) {d : ℕ} (s : Grade d)
    (hz : ∀ i, f.app (W O i) (s.val i) = 0) (y : Y) :
    atPoint q O u f hO y (actualAffineSectionRing_gradeInclusion q O u d s) = 0 := by
  by_contra he
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ((nonzero q O u f hO hu y s).mp he)
  have h : y ∈ Y.basicOpen (f.app (W O i) (s.val i)) := by
    rw [← Scheme.preimage_basicOpen]
    exact hi
  rw [hz, Y.basicOpen_zero] at h
  exact h

theorem detects [IsReduced Y] (hu : ∀ i j, IsUnit (u i j)) {d : ℕ} (s : Grade d)
    (hz : ∀ y, atPoint q O u f hO y (actualAffineSectionRing_gradeInclusion q O u d s) = 0)
    (i : ι) : f.app (W O i) (s.val i) = 0 := by
  have hc : IsCompact ((f ⁻¹ᵁ W O i : Y.Opens) : Set Y) := (Set.toFinite _).isCompact
  apply isNilpotent_iff_eq_zero.mp
  apply (Y.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hc _).mpr
  rw [← Scheme.preimage_basicOpen]
  apply bot_unique
  intro y hy
  exact ((nonzero q O u f hO hu y s).mpr
    (le_iSup (actualZariskiLinePowerSections_chartOpen O u s) i hy) (hz y)).elim

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
