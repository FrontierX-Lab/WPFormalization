import Papers.WP.Proof.Geometry.ActualDartMetric.AffineFlux
import Papers.WP.Proof.Critical.ShortConfigurationDartCounts

noncomputable section
set_option autoImplicit false
universe u w
open Set MeasureTheory
open scoped UpperHalfPlane ContDiff Interval
namespace WP.V5.Stage1.DartMetric
open WP.External.HyperbolicPacking WP.Critical.ShortConfiguration

/-- Exact real extension of the ORIGINAL dart's affine interval parameter. -/
def dartOrigin {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u,w} X) (d : NetworkDart N) : ℝ :=
  if d.2 then N.finish d.1 else N.start d.1

def dartSlope {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u,w} X) (d : NetworkDart N) : ℝ :=
  if d.2 then N.start d.1-N.finish d.1 else N.finish d.1-N.start d.1

lemma dartParameter_eq_affine {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u,w} X)
    (d : NetworkDart N) (t : unitInterval) :
    dartParameter N d t=dartOrigin N d+dartSlope N d*(t : ℝ) := by
  rcases d with ⟨e,b⟩
  cases b <;> simp only [dartParameter,dartOrigin,dartSlope,Bool.false_eq_true,ite_false,ite_true] <;> ring

lemma abs_dartSlope {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u,w} X) (d : NetworkDart N) :
    |dartSlope N d|=N.finish d.1-N.start d.1 := by
  have hpos : 0≤N.finish d.1-N.start d.1 := sub_nonneg.mpr (N.interval_pos d.1).le
  rcases d with ⟨e,b⟩
  cases b
  · exact abs_of_nonneg hpos
  · change |N.start e-N.finish e|=N.finish e-N.start e
    rw [abs_sub_comm,abs_of_nonneg hpos]

/-- The H² curve is the original source primitive with its actual dart's
orientation and normalized original edge interval. -/
def primitiveDartLift (S : QuotientSurface.{u}) (N : EmbeddedNetwork.{u,w} S.Point)
    (a : N.Edge → PrimitiveAxis S.Γ S.domain) (d : NetworkDart N) (t : ℝ) : ℍ :=
  affineAxis S (a d.1) (dartOrigin N d) (dartSlope N d) t

lemma primitiveDartLift_projects (S : QuotientSurface.{u}) (N : EmbeddedNetwork.{u,w} S.Point)
    (a : N.Edge → PrimitiveAxis S.Γ S.domain)
    (hcurve : ∀ e t,N.curve e t=S.project ((a e).axis t)) (d : NetworkDart N) (t : unitInterval) :
    S.project (primitiveDartLift S N a d t)=dartPoint N (d,t) := by
  change S.project ((a d.1).axis (dartOrigin N d+dartSlope N d*(t:ℝ)))=
    N.curve d.1 (dartParameter N d t)
  rw [hcurve,dartParameter_eq_affine]

lemma primitiveDartLift_continuous (S : QuotientSurface.{u}) (N : EmbeddedNetwork.{u,w} S.Point)
    (a : N.Edge → PrimitiveAxis S.Γ S.domain) (d : NetworkDart N) :
    Continuous (fun t : unitInterval => primitiveDartLift S N a d t) :=
  (a d.1).isometry.continuous.comp
    (continuous_const.add (continuous_const.mul continuous_subtype_val))

theorem primitiveDartLift_smooth_speed (S : QuotientSurface.{u}) (N : EmbeddedNetwork.{u,w} S.Point)
    (a : N.Edge → PrimitiveAxis S.Γ S.domain) (d : NetworkDart N) :
    ContDiff ℝ ∞ (fun t : ℝ => (primitiveDartLift S N a d t : ℂ)) ∧
      ∀ t : ℝ, ‖deriv (fun u : ℝ => (primitiveDartLift S N a d u : ℂ)) t‖ /
        (primitiveDartLift S N a d t).im=N.finish d.1-N.start d.1 := by
  have h:=affineAxis_smooth_speed S (a d.1) (dartOrigin N d) (dartSlope N d)
  simpa only [primitiveDartLift,abs_dartSlope] using h

theorem primitiveDartLift_horizontal_flux (S : QuotientSurface.{u}) (N : EmbeddedNetwork.{u,w} S.Point)
    (a : N.Edge → PrimitiveAxis S.Γ S.domain) (d : NetworkDart N) :
    |∫ t in (0 : ℝ)..1,
      (deriv (fun u : ℝ => (primitiveDartLift S N a d u : ℂ)) t).re /
        (primitiveDartLift S N a d t).im| ≤ N.finish d.1-N.start d.1 := by
  have h:=affineAxis_horizontal_flux S (a d.1) (dartOrigin N d) (dartSlope N d)
  simpa only [primitiveDartLift,abs_dartSlope] using h

end WP.V5.Stage1.DartMetric
