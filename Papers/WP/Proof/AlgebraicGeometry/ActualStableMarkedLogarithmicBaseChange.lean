import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealLocalEquations
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedDivisorBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicTwist

/-! The whole marked Cartier divisor and its logarithmic twist on
the Cartesian family of the original stable curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n) (f : T ⟶ S)

private abbrev p := pullback.fst F.prestable.projection f
private abbrev D := actualStableMarkingDivisorIdeal F
private abbrev D' := actualStableMarkingDivisorIdeal (cartesianStableFamily F f)

/-- The map from the actual changed whole divisor to the original
whole divisor, obtained from its Cartesian identification. -/
def actualStableMarkingDivisor_baseChangeMap : (D' F f).subscheme ⟶ (D F).subscheme :=
  (actualStableMarkingDivisor_cartesianIso F f).hom ≫ pullback.snd (p F f) (D F).subschemeι

/-- The actual inclusions of all ordered markings give a Cartesian
square with their whole divisor map. -/
theorem actualStableMarkingDivisor_baseChange_isPullback :
    IsPullback (D' F f).subschemeι (actualStableMarkingDivisor_baseChangeMap F f)
      (p F f) (D F).subschemeι := by
  let e := actualStableMarkingDivisor_cartesianIso F f
  have hfst := actualStableMarkingDivisor_cartesianIso_fst F f
  have w : (D' F f).subschemeι ≫ p F f = actualStableMarkingDivisor_baseChangeMap F f ≫
      (D F).subschemeι := by
    rw [← hfst, actualStableMarkingDivisor_baseChangeMap, Category.assoc, Category.assoc,
      pullback.condition]
  exact IsPullback.of_iso_pullback ⟨w⟩ e hfst rfl

/-- The actual β comparison is formed for the whole marking ideal
on the literal Cartesian total space. -/
def actualStableMarkingIdealModule_baseChangeMap :
    (Scheme.Modules.pullback (p F f)).obj (actualStableMarkingIdealModule F) ⟶
      actualStableMarkingIdealModule (cartesianStableFamily F f) :=
  beta (D F).subschemeι (D' F f).subschemeι (p F f)
    (actualStableMarkingDivisor_baseChangeMap F f)
    (actualStableMarkingDivisor_baseChange_isPullback F f).w

/-- The whole marked ideal comparison intertwines the original
inclusions into the two structure sheaves. -/
theorem actualStableMarkingIdealModule_baseChangeMap_inclusion :
    actualStableMarkingIdealModule_baseChangeMap F f ≫ inclusion (D' F f).subschemeι =
      (Scheme.Modules.pullback (p F f)).map (inclusion (D F).subschemeι) ≫
        (WP.Geometry.GlobalConormal.unitPullbackIso (p F f)).hom :=
  beta_inclusion _ _ _ _ _

/-- The whole Cartier ideal of the ordered markings commutes with the
actual Cartesian change along any base map. -/
theorem actualStableMarkingIdealModule_baseChangeMap_isIso :
    IsIso (actualStableMarkingIdealModule_baseChangeMap F f) := by
  let σ := (D F).subschemeι
  let τ := (D' F f).subschemeι
  let g := actualStableMarkingDivisor_baseChangeMap F f
  have hComap : τ.ker = σ.ker.comap (p F f) := by
    simp only [σ, τ, Scheme.IdealSheafData.ker_subschemeι]
    exact actualStableMarkingDivisorIdeal_baseChange F f
  change IsIso (beta σ τ (p F f) g (actualStableMarkingDivisor_baseChange_isPullback F f).w)
  refine cartierBeta_isIso_of_regular_local_equations σ τ (p F f) g _ hComap ?_ ?_
  · intro x
    simpa only [σ, Scheme.IdealSheafData.ker_subschemeι] using
      actualStableMarkingDivisorIdeal_effectiveCartier_over_any_base F x
  · intro x
    simpa only [τ, Scheme.IdealSheafData.ker_subschemeι] using
      actualStableMarkingDivisorIdeal_effectiveCartier_over_any_base (cartesianStableFamily F f) x

/-- The marked logarithmic twist follows the actual Cartesian change
of the original stable family and the given line coefficients. -/
def actualStableMarkedLogarithmicTwist_baseChangeIso (M : F.prestable.curve.Modules) :
    (Scheme.Modules.pullback (p F f)).obj (actualStableMarkedLogarithmicTwist F M) ≅
      actualStableMarkedLogarithmicTwist (cartesianStableFamily F f)
        ((Scheme.Modules.pullback (p F f)).obj M) := by
  let N := actualStableMarkingIdealModule F
  let θ := WP.Geometry.ModuleHomSheaf.Pullback.comparison (p F f) N M
  let : IsIso θ := actualStableMarkedLogarithmicTwist_homComparison_isIso_over_any_base F (p F f) M
  let : IsIso (actualStableMarkingIdealModule_baseChangeMap F f) :=
    actualStableMarkingIdealModule_baseChangeMap_isIso F f
  exact asIso θ ≪≫ WP.Geometry.ModuleHomSheaf.Pullback.homIso
    (cartesianStableFamily F f).prestable.curve
    (asIso (actualStableMarkingIdealModule_baseChangeMap F f)) (Iso.refl _)

section FamilyIso

variable {B : Scheme.{0}} {g n : ℕ} {H F : StableMarkedCurveFamily B g n}
  (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
    H.prestable.marks F.prestable.marks)

/-- Pulling back the actual whole marking ideal along a marked-family
isomorphism recovers the actual whole ideal on the source family. -/
def actualStableMarkingIdealModule_familyIso :
    (Scheme.Modules.pullback a.iso.hom).obj (actualStableMarkingIdealModule F) ≅
      actualStableMarkingIdealModule H := by
  let J := actualStableMarkingDivisorIdeal H
  let I := actualStableMarkingDivisorIdeal F
  let e := actualStableMarkingDivisor_familyIso a
  let h := actualStableMarkingDivisor_familyIso_fst a
  let q := e.hom ≫ pullback.snd a.iso.hom I.subschemeι
  have w : J.subschemeι ≫ a.iso.hom = q ≫ I.subschemeι := by
    rw [← h, Category.assoc, pullback.condition, ← Category.assoc]
  let φ := beta I.subschemeι J.subschemeι a.iso.hom q w
  have hComap : J.subschemeι.ker = I.subschemeι.ker.comap a.iso.hom := by
    simp only [Scheme.IdealSheafData.ker_subschemeι]
    exact actualStableMarkingDivisorIdeal_familyIso a
  let : IsIso φ := cartierBeta_isIso_of_regular_local_equations _ _ _ _ _ hComap
    (fun x => by
      simpa only [Scheme.IdealSheafData.ker_subschemeι] using
        actualStableMarkingDivisorIdeal_effectiveCartier_over_any_base F x)
    (fun x => by
      simpa only [Scheme.IdealSheafData.ker_subschemeι] using
        actualStableMarkingDivisorIdeal_effectiveCartier_over_any_base H x)
  exact asIso φ

/-- The actual logarithmic twists preserve any given comparison of the
underlying line modules along an exact marked-family isomorphism. -/
def actualStableMarkedLogarithmicTwist_familyIso
    (M : F.prestable.curve.Modules) (N : H.prestable.curve.Modules)
    (h : (Scheme.Modules.pullback a.iso.hom).obj M ≅ N) :
    (Scheme.Modules.pullback a.iso.hom).obj (actualStableMarkedLogarithmicTwist F M) ≅
      actualStableMarkedLogarithmicTwist H N := by
  let θ := WP.Geometry.ModuleHomSheaf.Pullback.comparison a.iso.hom
    (actualStableMarkingIdealModule F) M
  let : IsIso θ :=
    actualStableMarkedLogarithmicTwist_homComparison_isIso_over_any_base F a.iso.hom M
  exact asIso θ ≪≫ WP.Geometry.ModuleHomSheaf.Pullback.homIso H.prestable.curve
    (actualStableMarkingIdealModule_familyIso a) h

end FamilyIso

end WP.AlgebraicGeometry.MarkedCurves
