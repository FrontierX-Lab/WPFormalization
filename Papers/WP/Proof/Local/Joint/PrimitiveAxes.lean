import Papers.WP.Proof.Local.Joint.SourceSurface

/-! Actual holonomy/axis compatibility, beyond agreement of scalar lengths.
The source primitive catalog contains exactly all primitive axial classes.
Parabolics are not closed geodesics and do not enter this catalog; they remain
in the separate rooted group windows defined in WPV5Local.PrimitiveWindows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory
namespace WP.V5.Local.Joint
open WP.V5.Local WP.V5.Local.Representation
open WP.External.HyperbolicPacking

/-- An actual primitive axial PSL deck transformation with a physical unit
speed axis. The period is not an arbitrary label attached to a conjugacy class. -/
structure PSLAxis (Γ : SurfaceGroup) where
  deck : Deck Γ
  axis : ℝ → ℍ
  isometry : Isometry axis
  period : ℝ
  period_pos : 0 < period
  translates : ∀ t, (deck : PSL2) • axis t = axis (t + period)
  primitive : ∀ b : Deck Γ, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ deck

def pslConjugateOrInverse {Γ : SurfaceGroup} (a b : Deck Γ) : Prop :=
  ∃ c : Deck Γ, b = c * a * c⁻¹ ∨ b = c * a⁻¹ * c⁻¹

def axisToPSL (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (a : PrimitiveAxis S.Γ S.domain) : PSLAxis (sourceGroup S h) where
  deck := (sourceDeckEquiv S).symm a.deck
  axis := a.axis
  isometry := a.isometry
  period := a.period
  period_pos := a.period_pos
  translates t := by
    rw [← sourceDeckEquiv_action S ((sourceDeckEquiv S).symm a.deck)]
    simpa only [MulEquiv.apply_symm_apply] using a.translates t
  primitive b m hm hb := by
    apply a.primitive (sourceDeckEquiv S b) m hm
    calc
      (sourceDeckEquiv S b) ^ m = sourceDeckEquiv S (b ^ m) := (map_pow _ _ _).symm
      _ = sourceDeckEquiv S ((sourceDeckEquiv S).symm a.deck) := congrArg (sourceDeckEquiv S) hb
      _ = a.deck := MulEquiv.apply_symm_apply _ _

def axisToSource (S : QuotientSurface.{u}) (hc : S.domain = univ) (h : DeckRegularity S)
    (a : PSLAxis (sourceGroup S h)) : PrimitiveAxis S.Γ S.domain where
  deck := sourceDeckEquiv S a.deck
  axis := a.axis
  isometry := a.isometry
  period := a.period
  period_pos := a.period_pos
  translates := a.translates
  in_domain t := hc ▸ mem_univ (a.axis t)
  primitive b m hm hb := by
    apply a.primitive ((sourceDeckEquiv S).symm b) m hm
    calc
      ((sourceDeckEquiv S).symm b) ^ m = (sourceDeckEquiv S).symm (b ^ m) := (map_pow _ _ _).symm
      _ = (sourceDeckEquiv S).symm (sourceDeckEquiv S a.deck) := congrArg (sourceDeckEquiv S).symm hb
      _ = a.deck := MulEquiv.symm_apply_apply _ _

theorem conjugacy_transport (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (a b : Deck (sourceGroup S h)) :
    pslConjugateOrInverse a b ↔
      conjugateOrInverse (sourceDeckEquiv S a) (sourceDeckEquiv S b) := by
  let e : Deck (sourceGroup S h) ≃* S.Γ := sourceDeckEquiv S
  change pslConjugateOrInverse a b ↔ conjugateOrInverse (e a) (e b)
  constructor
  · rintro ⟨c, hc | hc⟩
    · refine ⟨e c, Or.inl ?_⟩
      simpa only [map_mul, map_inv] using congrArg e hc
    · refine ⟨e c, Or.inr ?_⟩
      simpa only [map_mul, map_inv] using congrArg e hc
  · rintro ⟨c, hc | hc⟩
    · refine ⟨e.symm c, Or.inl ?_⟩
      apply e.injective
      simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using hc
    · refine ⟨e.symm c, Or.inr ?_⟩
      apply e.injective
      simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using hc

def pslAxisTrace (Γ : SurfaceGroup) (a : PSLAxis Γ) : Set (OrbitSurface Γ) :=
  projection Γ '' range a.axis

/-- The curve observable is the same physical axis, with the same period. -/
def sourceCurveAxis (S : QuotientSurface.{u}) (C : PrimitiveGeometry.{u,v} S)
    (h : DeckRegularity S) (γ : C.Primitive) : PSLAxis (sourceGroup S h) :=
  axisToPSL S h (C.representative γ)

@[simp] theorem sourceCurveAxis_period (S : QuotientSurface.{u})
    (C : PrimitiveGeometry.{u,v} S) (h : DeckRegularity S) (γ : C.Primitive) :
    (sourceCurveAxis S C h γ).period = C.length γ := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem sourceCurveAxis_trace (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (h : DeckRegularity S)
    (hΓ : QuotientGeometrySpecification (sourceGroup S h)) (γ : C.Primitive) :
    let := metricSpaceFromSpecification (sourceGroup S h) hΓ
    sourceIsometry S hc h hΓ '' C.trace γ =
      pslAxisTrace (sourceGroup S h) (sourceCurveAxis S C h γ) := by
  rw [PrimitiveGeometry.trace, Set.image_image]
  change (sourceIsometry S hc h hΓ ∘ S.project) '' range (C.representative γ).axis = _
  have hf : sourceIsometry S hc h hΓ ∘ S.project = projection (sourceGroup S h) := by
    funext z
    exact sourceIsometry_projection S hc h hΓ z
  rw [hf]
  rfl

/-- This source catalog exhausts the actual PSL axial conjugacy classes;
there is no additional set of curves chosen just to match lengths. -/
theorem sourceCurveAxis_complete (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (C : PrimitiveGeometry.{u,v} S) (h : DeckRegularity S)
    (a : PSLAxis (sourceGroup S h)) :
    ∃ γ : C.Primitive,
      pslConjugateOrInverse (sourceCurveAxis S C h γ).deck a.deck ∧
      C.length γ = a.period ∧
      S.project '' range (C.representative γ).axis = S.project '' range a.axis := by
  let b := axisToSource S hc h a
  refine ⟨C.classOf b, ?_, C.period_class b, C.trace_class b⟩
  apply (conjugacy_transport S h _ _).mpr
  change conjugateOrInverse
    (sourceDeckEquiv S ((sourceDeckEquiv S).symm (C.representative (C.classOf b)).deck))
    (sourceDeckEquiv S a.deck)
  rw [MulEquiv.apply_symm_apply]
  exact (C.class_eq_iff (C.representative (C.classOf b)) b).mp (C.class_representative _)

/-- Separate ordinary hyperbolic geometry obligation, if an analytic observer
uses infimal displacement instead of the existing physical axial period.
This is not assumed as a local-law or spectral conclusion. -/
def AxisPeriodTranslationLength (Γ : SurfaceGroup) : Prop :=
  ∀ a : PSLAxis Γ, a.period = sInf (range fun z : ℍ => dist z ((a.deck : PSL2) • z))

end WP.V5.Local.Joint
