import Papers.WP.Proof.Geometry.CoherentIntrinsicTransport.SourceAxis
import Mathlib.MeasureTheory.Measure.Map

noncomputable section
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.IntrinsicULift
open Set Metric MeasureTheory
open WP.External.HyperbolicPacking

def pointEquiv (X : Type) [MetricSpace X] : ULift.{u} X ≃ᵢ X :=
  ⟨Equiv.ulift, Isometry.of_dist_eq fun _ _ => rfl⟩

def liftArea {X : Type} [MeasurableSpace X] (μ : Measure X) : Measure (ULift.{u} X) :=
  μ.map ULift.up

theorem liftArea_image {X : Type} [MeasurableSpace X] (μ : Measure X) (s : Set X) :
    liftArea.{u} μ (ULift.up '' s) = μ s := by
  have he : MeasurableEmbedding (ULift.up : X → ULift.{u} X) :=
    MeasurableEquiv.ulift.symm.measurableEmbedding
  rw [liftArea, he.map_apply]
  rw [Set.preimage_image_eq s ULift.up_injective]

theorem liftArea_univ {X : Type} [MeasurableSpace X] (μ : Measure X) :
    liftArea.{u} μ univ = μ univ := by
  rw [liftArea, Measure.map_apply measurable_up MeasurableSet.univ, Set.preimage_univ]

theorem ball_up (X : Type) [MetricSpace X] (p : X) (r : ℝ) :
    Metric.ball (ULift.up p : ULift.{u} X) r = ULift.up '' Metric.ball p r := by
  ext q
  rcases q with ⟨q⟩
  constructor
  · intro h
    exact ⟨q, h, rfl⟩
  · rintro ⟨x, hx, he⟩
    have heq : x = q := ULift.up_injective he
    subst x
    exact hx

/-- A pure universe enlargement of an EXISTING actual surface: same real
matrix/isometry group, lift domain and covering projection, with points
wrapped by ULift and the physical area genuinely pushed forward. -/
def liftSurface (S : QuotientSurface.{0}) : QuotientSurface.{u} where
  Point := ULift.{u} S.Point
  area := liftArea S.area
  finite_area := by rw [liftArea_univ]; exact S.finite_area
  Γ := S.Γ
  domain := S.domain
  domain_nonempty := S.domain_nonempty
  domain_closed := S.domain_closed
  domain_convex := S.domain_convex
  domain_geodesic_boundary := S.domain_geodesic_boundary
  invariant := S.invariant
  free := S.free
  proper_orbit := S.proper_orbit
  orientation_preserving := S.orientation_preserving
  project z := ULift.up (S.project z)
  surjective_on_domain p := by
    obtain ⟨z, hz, he⟩ := S.surjective_on_domain p.down
    exact ⟨z, hz, by cases p; simpa only [ULift.up_inj] using he⟩
  local_area z hz := by
    obtain ⟨r, hr, hsub, hi, ha⟩ := S.local_area z hz
    refine ⟨r, hr, hsub, ?_, ?_⟩
    · exact hi
    · intro A hA hm
      change liftArea S.area ((ULift.up ∘ S.project) '' A) = volume A
      rw [Set.image_comp, liftArea_image]
      exact ha A hA hm
  fibers z hz q hq := by
    rw [ULift.up_inj]
    exact S.fibers z hz q hq
  quotient_distance := S.quotient_distance

theorem liftSurface_group (S : QuotientSurface.{0}) : (liftSurface.{u} S).Γ = S.Γ := rfl

theorem liftSurface_domain (S : QuotientSurface.{0}) :
    (liftSurface.{u} S).domain = S.domain := rfl

theorem liftSurface_projection (S : QuotientSurface.{0}) (z : ℍ) :
    (liftSurface.{u} S).project z = ULift.up (S.project z) := rfl

theorem liftSurface_dist_up (S : QuotientSurface.{0}) (p q : S.Point) :
    dist (ULift.up p : (liftSurface.{u} S).Point) (ULift.up q) = dist p q := rfl

theorem liftSurface_area_image (S : QuotientSurface.{0}) (s : Set S.Point) :
    (liftSurface.{u} S).area (ULift.up '' s) = S.area s := liftArea_image S.area s

theorem liftSurface_area_univ (S : QuotientSurface.{0}) :
    (liftSurface.{u} S).area univ = S.area univ := liftArea_univ S.area

end WP.V5.Stage1.IntrinsicULift
