import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableMarkingPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableMarkedTwist
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealLocalEquations

/-! The whole marked Cartier divisor and its logarithmic twist on
the Cartesian family of the original prestable curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

open WP.Geometry.Prestable

variable {S T : Scheme.{0}} {g n : ℕ} (F : PointedPrestableFamily S g n) (f : T ⟶ S)

private abbrev p := pullback.fst F.projection f
private abbrev D := markingDivisorIdeal F
private abbrev D' := markingDivisorIdeal (cartesianPrestableFamily F f)

/-- The map from the actual changed whole divisor to the original
whole divisor, obtained from its Cartesian identification. -/
def markingDivisor_baseChangeMap : (D' F f).subscheme ⟶ (D F).subscheme :=
  (markingDivisor_cartesianIso F f).hom ≫ pullback.snd (p F f) (D F).subschemeι

/-- The actual inclusions of all ordered markings give a Cartesian
square with their whole divisor map. -/
theorem markingDivisor_baseChange_isPullback :
    IsPullback (D' F f).subschemeι (markingDivisor_baseChangeMap F f)
      (p F f) (D F).subschemeι := by
  let e := markingDivisor_cartesianIso F f
  have hfst := markingDivisor_cartesianIso_fst F f
  have w : (D' F f).subschemeι ≫ p F f = markingDivisor_baseChangeMap F f ≫
      (D F).subschemeι := by
    rw [← hfst, markingDivisor_baseChangeMap, Category.assoc, Category.assoc,
      pullback.condition]
  exact IsPullback.of_iso_pullback ⟨w⟩ e hfst rfl

/-- The actual β comparison is formed for the whole marking ideal
on the literal Cartesian total space. -/
def markingIdealModule_baseChangeMap :
    (Scheme.Modules.pullback (p F f)).obj (markingIdealModule F) ⟶
      markingIdealModule (cartesianPrestableFamily F f) :=
  beta (D F).subschemeι (D' F f).subschemeι (p F f)
    (markingDivisor_baseChangeMap F f)
    (markingDivisor_baseChange_isPullback F f).w

/-- The whole marked ideal comparison intertwines the original
inclusions into the two structure sheaves. -/
theorem markingIdealModule_baseChangeMap_inclusion :
    markingIdealModule_baseChangeMap F f ≫ inclusion (D' F f).subschemeι =
      (Scheme.Modules.pullback (p F f)).map (inclusion (D F).subschemeι) ≫
        (WP.Geometry.GlobalConormal.unitPullbackIso (p F f)).hom :=
  beta_inclusion _ _ _ _ _

/-- The whole Cartier ideal of the ordered markings commutes with the
actual Cartesian change along any base map. -/
theorem markingIdealModule_baseChangeMap_isIso :
    IsIso (markingIdealModule_baseChangeMap F f) := by
  let σ := (D F).subschemeι
  let τ := (D' F f).subschemeι
  let g := markingDivisor_baseChangeMap F f
  have hComap : τ.ker = σ.ker.comap (p F f) := by
    simp only [σ, τ, Scheme.IdealSheafData.ker_subschemeι]
    exact markingDivisorIdeal_baseChange F f
  change IsIso (beta σ τ (p F f) g (markingDivisor_baseChange_isPullback F f).w)
  refine cartierBeta_isIso_of_regular_local_equations σ τ (p F f) g _ hComap ?_ ?_
  · intro x
    simpa only [σ, Scheme.IdealSheafData.ker_subschemeι] using
      markingDivisorIdeal_effectiveCartier F x
  · intro x
    simpa only [τ, Scheme.IdealSheafData.ker_subschemeι] using
      markingDivisorIdeal_effectiveCartier (cartesianPrestableFamily F f) x

/-- The marked logarithmic twist follows the actual Cartesian change
of the original prestable family and the given line coefficients. -/
def markedLogarithmicTwist_baseChangeIso (M : F.curve.Modules) :
    (Scheme.Modules.pullback (p F f)).obj (markedLogarithmicTwist F M) ≅
      markedLogarithmicTwist (cartesianPrestableFamily F f)
        ((Scheme.Modules.pullback (p F f)).obj M) := by
  let N := markingIdealModule F
  let θ := WP.Geometry.ModuleHomSheaf.Pullback.comparison (p F f) N M
  let : IsIso θ := markedLogarithmicTwist_homComparison_isIso F (p F f) M
  let : IsIso (markingIdealModule_baseChangeMap F f) :=
    markingIdealModule_baseChangeMap_isIso F f
  exact asIso θ ≪≫ WP.Geometry.ModuleHomSheaf.Pullback.homIso
    (cartesianPrestableFamily F f).curve
    (asIso (markingIdealModule_baseChangeMap F f)) (Iso.refl _)

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
