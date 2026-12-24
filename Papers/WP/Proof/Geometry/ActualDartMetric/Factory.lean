import Papers.WP.Proof.Geometry.ActualDartMetric.LiftedFlux
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Catalogue

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane ContDiff Interval
namespace WP.V5.Stage1.DartMetric
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.FinitePrimitive

/-- The actual finite-family creator's original primitive for EACH edge.
This is not a new freely chosen geodesic-field interface. -/
def familyPrimitive (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) {r : ℕ} (gamma : Fin r → B.curves.Primitive)
    (hinj : Function.Injective gamma) (e : (actualFamilyNetwork B hc l gamma hinj).Edge) :
    PrimitiveAxis B.surface.Γ B.surface.domain := B.curves.representative (gamma e.1)

lemma familyPrimitive_curve (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) {r : ℕ} (gamma : Fin r → B.curves.Primitive)
    (hinj : Function.Injective gamma) (e : (actualFamilyNetwork B hc l gamma hinj).Edge) (t : ℝ) :
    (actualFamilyNetwork B hc l gamma hinj).curve e t=
      B.surface.project ((familyPrimitive B hc l gamma hinj e).axis t) := rfl

/-- A real H² lift of an ORIGINAL finite-family dart is identified with a
single deck-translated original primitive, at the exact original normalized
interval parameter. Its smooth speed and flux budget are conclusions. -/
theorem actual_family_dart_lift_flux (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) {r : ℕ} (gamma : Fin r → B.curves.Primitive)
    (hinj : Function.Injective gamma) (d : NetworkDart (actualFamilyNetwork B hc l gamma hinj))
    (g : C(unitInterval,ℍ))
    (hg : ∀ t,B.surface.project (g t)=dartPoint (actualFamilyNetwork B hc l gamma hinj) (d,t)) :
    ∃ b : B.surface.Γ,
      (∀ t : unitInterval,g t=primitiveDartLift B.surface (actualFamilyNetwork B hc l gamma hinj)
        (fun e=>sourceConjugateAxis B.surface (familyPrimitive B hc l gamma hinj e) b) d t) ∧
      (sourceConjugateAxis B.surface (familyPrimitive B hc l gamma hinj d.1) b).period=
        B.curves.length (gamma d.1.1) ∧
      ContDiff ℝ ∞ (fun t : ℝ => (primitiveDartLift B.surface (actualFamilyNetwork B hc l gamma hinj)
        (fun e=>sourceConjugateAxis B.surface (familyPrimitive B hc l gamma hinj e) b) d t : ℂ)) ∧
      (∀ t : ℝ,‖deriv (fun u : ℝ => (primitiveDartLift B.surface (actualFamilyNetwork B hc l gamma hinj)
        (fun e=>sourceConjugateAxis B.surface (familyPrimitive B hc l gamma hinj e) b) d u : ℂ)) t‖ /
        (primitiveDartLift B.surface (actualFamilyNetwork B hc l gamma hinj)
          (fun e=>sourceConjugateAxis B.surface (familyPrimitive B hc l gamma hinj e) b) d t).im=
        (actualFamilyNetwork B hc l gamma hinj).finish d.1-(actualFamilyNetwork B hc l gamma hinj).start d.1) ∧
      |∫ t in (0 : ℝ)..1,
        (deriv (fun u : ℝ => (primitiveDartLift B.surface (actualFamilyNetwork B hc l gamma hinj)
          (fun e=>sourceConjugateAxis B.surface (familyPrimitive B hc l gamma hinj e) b) d u : ℂ)) t).re /
          (primitiveDartLift B.surface (actualFamilyNetwork B hc l gamma hinj)
            (fun e=>sourceConjugateAxis B.surface (familyPrimitive B hc l gamma hinj e) b) d t).im| ≤
        (actualFamilyNetwork B hc l gamma hinj).finish d.1-(actualFamilyNetwork B hc l gamma hinj).start d.1 :=
  lifted_dart_has_physical_extension B.surface hc l (actualFamilyNetwork B hc l gamma hinj)
    (familyPrimitive B hc l gamma hinj) (familyPrimitive_curve B hc l gamma hinj) d g hg

end WP.V5.Stage1.DartMetric
