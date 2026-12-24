import Papers.WP.Proof.Local.Joint.PrimitiveAxes
import Papers.WP.Proof.External.ShortFillingGeometry

/-! A specification of the remaining classical common realization, over the
existing G.Moduli and G.wpMeasure. No instance or existence theorem is given.
The effective group, point map, and curve axes are derived from A's same
actual quotient presentation; none can be independently selected to force a
local law, factorial identity, spectral limit, or recurrence conclusion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory
namespace WP.V5.Local.Joint
open WP.V5.Local WP.V5.Local.Representation WP.External
open WP.External.HyperbolicPacking

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}

/-- Exactly the existing complete-domain hypothesis, normally supplied by
AmbientCurveCompatibility.complete_domain. It concerns the original ambient
surface, not the convex domain of a cut component. -/
abbrev CompleteAmbient (A : AmbientRealization H) : Prop :=
  ∀ g n X, (A.model g n X).surface.domain = univ

/-- UNCONSTRUCTED classical specification over the same WP source family.
The fields prove normal geometric/measure compatibility of fixed formulas.
In particular `group` below is a definition from A, not a field or a general
measurable map into arbitrary subgroups. -/
structure SourceBundle (A : AmbientRealization H) (hcomplete : CompleteAmbient A) : Prop where
  regularity : ∀ g n, WP.Stable g n → ∀ X : G.Moduli g n (fun _ => 0),
    DeckRegularity (A.model g n X).surface
  geometry : ∀ g n (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)),
    QuotientGeometrySpecification
      (sourceGroup (A.model g n X).surface (regularity g n hs X))
  areaCompatibility : ∀ g n (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)),
    SourceAreaCompatibility (A.model g n X).surface (hcomplete g n X)
      (regularity g n hs X) (geometry g n hs X)
  measurableGroup : ∀ g n (hs : WP.Stable g n),
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      (sourceGroup (A.model g n X).surface (regularity g n hs X)).val)

namespace SourceBundle
variable {A : AmbientRealization H} {hcomplete : CompleteAmbient A}
  (B : SourceBundle A hcomplete)

/-- The actual source deck preimage, with supplied ordinary regularity proofs. -/
@[reducible] def group (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) : SurfaceGroup :=
  sourceGroup (A.model g n X).surface (B.regularity g n hs X)

@[simp] theorem group_deck (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    Deck (B.group g n hs X) = sourceDeck (A.model g n X).surface := rfl

/-- The point isometry is derived, fixed on every universal-cover point. -/
def pointIsometry (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) :
    let := metricSpaceFromSpecification (B.group g n hs X) (B.geometry g n hs X)
    (A.model g n X).surface.Point ≃ᵢ OrbitSurface (B.group g n hs X) :=
  sourceIsometry (A.model g n X).surface (hcomplete g n X)
    (B.regularity g n hs X) (B.geometry g n hs X)

@[simp] theorem pointIsometry_projection (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (z : ℍ) :
    let := metricSpaceFromSpecification (B.group g n hs X) (B.geometry g n hs X)
    B.pointIsometry g n hs X ((A.model g n X).surface.project z) =
      projection (B.group g n hs X) z :=
  sourceIsometry_projection _ _ _ _ z

theorem area_eq_source (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    area (B.group g n hs X) univ = (A.model g n X).surface.area univ := by
  have ha := B.areaCompatibility g n hs X
  change MeasurePreserving (sourceIsometry _ _ _ _) _ _ at ha
  rw [← ha.map_eq, Measure.map_apply ha.measurable MeasurableSet.univ, Set.preimage_univ]

/-- Actual Gauss--Bonnet equality, derived from the existing source's
physical area; area is never defined to be the topological number. -/
theorem actualArea (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    area (B.group g n hs X) univ =
      ENNReal.ofReal (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ))) := by
  rw [B.area_eq_source, (A.model g n X).gauss_bonnet]
  have he := (A.model g n X).euler_eq
  rw [(A.topology g n X).1, (A.topology g n X).2, A.cusped g n X] at he
  have heR := congrArg (fun k : ℕ => (k : ℝ)) he
  push_cast at heR
  congr 1
  congr 1
  linarith

theorem cofinite (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) : IsCofinite (B.group g n hs X) := by
  constructor
  · rw [B.actualArea]
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    have hr : (2 : ℝ) < 2 * (g : ℝ) + (n : ℝ) := by exact_mod_cast hs
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith)
  · rw [B.area_eq_source]
    exact (A.model g n X).surface.finite_area

def cofiniteGroup (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) : CofiniteSurfaceGroup :=
  ⟨B.group g n hs X, B.cofinite g n hs X⟩

/-- Actual holonomy and physical unit-speed axis of the pre-existing WP curve. -/
def curveAxis (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (γ : H.Primitive g n X) : PSLAxis (B.group g n hs X) :=
  sourceCurveAxis (A.model g n X).surface (A.model g n X).curves
    (B.regularity g n hs X) (A.primitiveEquiv g n X γ)

theorem curveAxis_length (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (γ : H.Primitive g n X) :
    (B.curveAxis g n hs X γ).period = H.length γ := A.length_eq g n X γ

theorem curveAxis_trace (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (γ : H.Primitive g n X) :
    let := metricSpaceFromSpecification (B.group g n hs X) (B.geometry g n hs X)
    B.pointIsometry g n hs X ''
      (A.model g n X).curves.trace (A.primitiveEquiv g n X γ) =
      pslAxisTrace (B.group g n hs X) (B.curveAxis g n hs X γ) :=
  sourceCurveAxis_trace _ _ _ _ _ _

/-- The same normalized WP probability source; no alternate probability
domain or replacement WP law is introduced by the realization bridge. -/
def groupLaw (g n : ℕ) (hs : WP.Stable g n) : Measure SubgroupState :=
  (wpProbability G g n).map (fun X => (B.group g n hs X).val)

end SourceBundle
end WP.V5.Local.Joint
