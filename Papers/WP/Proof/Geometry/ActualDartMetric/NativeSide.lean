import Papers.WP.Proof.Geometry.ActualDartMetric.Factory
import Papers.WP.Proof.Geometry.ActualCorePI1.ActualOrbit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane ContDiff Interval
namespace WP.V5.Stage1.DartMetric
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.FinitePrimitive

/-- The SAME original graph dart, as a point in its OWN actually constructed
native support. This is not the RN frontier curve or a replacement circle. -/
def nativeGraphDart (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support=carrier B s) (hNon : 2 ≤ s.card ∨ ∃ gamma ∈ s,¬SimpleTrace B gamma)
    (d : NetworkDart N) (t : unitInterval) :
    (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.Point :=
  CorePI1.actualCarrierPoint B hc l s z hz N hN hNon ⟨dartPoint N (d,t),dartPoint_mem_support N (d,t)⟩

theorem nativeGraphDart_ambient (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support=carrier B s) (hNon : 2 ≤ s.card ∨ ∃ gamma ∈ s,¬SimpleTrace B gamma)
    (d : NetworkDart N) (t : unitInterval) :
    (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).point
      (nativeGraphDart B hc l s z hz N hN hNon d t)=dartPoint N (d,t) :=
  CorePI1.actualCarrierPoint_ambient B hc l s z hz N hN hNon _

/-- Partial-core lift hypotheses give the original complete-source triangle.
Membership in the REAL closed core domain is retained explicitly; the
arbitrary outside-domain value of Q.project is never used as a covering. -/
theorem nativeGraphDart_lift_original (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support=carrier B s) (hNon : 2 ≤ s.card ∨ ∃ gamma ∈ s,¬SimpleTrace B gamma)
    (d : NetworkDart N) (g : C(unitInterval,ℍ))
    (hgD : ∀ t,g t ∈ (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.domain)
    (hgP : ∀ t,(CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.project (g t)=
      nativeGraphDart B hc l s z hz N hN hNon d t) :
    ∀ t,B.surface.project (g t)=dartPoint N (d,t) := by
  intro t
  calc
    B.surface.project (g t) =
        (CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).point
          ((CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.project (g t)) :=
      (CorePI1.actualPiecePoint_project B hc l s z hz N hN hNon (g t) (hgD t)).symm
    _ = _ := by rw [hgP t,nativeGraphDart_ambient]

/-- Physical primitive for the ORIGINAL finite-set network edge. -/
def cataloguePrimitive (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (e : (catalogueNetwork B hc l s).Edge) : PrimitiveAxis B.surface.Γ B.surface.domain :=
  familyPrimitive B hc l (catalogueTuple B s) (catalogueTuple_injective B s) e

/-- The actual native graph side is metrically identified from its genuine
partial-cover lift. Same-Q graph, source primitive, physical period,
orientation and duration all remain literal. No face-chart extension,
corner regularity, area bound or global ambient isometry is assumed. -/
theorem native_catalogue_dart_has_physical_extension
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
    [PreconnectedSpace (catalogueNetwork B hc l s).support]
    (hNon : 2 ≤ s.card ∨ ∃ gamma ∈ s,¬SimpleTrace B gamma)
    (d : NetworkDart (catalogueNetwork B hc l s)) (g : C(unitInterval,ℍ))
    (hgD : ∀ t,g t ∈ (CoreAmbientCut.actualCorePiece B hc l s z hz
      (catalogueNetwork B hc l s) (catalogueNetwork_support B hc l s) hNon).model.surface.domain)
    (hgP : ∀ t,(CoreAmbientCut.actualCorePiece B hc l s z hz
      (catalogueNetwork B hc l s) (catalogueNetwork_support B hc l s) hNon).model.surface.project (g t)=
      nativeGraphDart B hc l s z hz (catalogueNetwork B hc l s) (catalogueNetwork_support B hc l s) hNon d t) :
    ∃ b : B.surface.Γ,
      (∀ t : unitInterval,g t=primitiveDartLift B.surface (catalogueNetwork B hc l s)
        (fun e=>sourceConjugateAxis B.surface (cataloguePrimitive B hc l s e) b) d t) ∧
      (sourceConjugateAxis B.surface (cataloguePrimitive B hc l s d.1) b).period=
        B.curves.length (catalogueTuple B s d.1.1) ∧
      ContDiff ℝ ∞ (fun t : ℝ => (primitiveDartLift B.surface (catalogueNetwork B hc l s)
        (fun e=>sourceConjugateAxis B.surface (cataloguePrimitive B hc l s e) b) d t : ℂ)) ∧
      (∀ t : ℝ,‖deriv (fun u : ℝ => (primitiveDartLift B.surface (catalogueNetwork B hc l s)
        (fun e=>sourceConjugateAxis B.surface (cataloguePrimitive B hc l s e) b) d u : ℂ)) t‖ /
        (primitiveDartLift B.surface (catalogueNetwork B hc l s)
          (fun e=>sourceConjugateAxis B.surface (cataloguePrimitive B hc l s e) b) d t).im=
        (catalogueNetwork B hc l s).finish d.1-(catalogueNetwork B hc l s).start d.1) ∧
      |∫ t in (0 : ℝ)..1,
        (deriv (fun u : ℝ => (primitiveDartLift B.surface (catalogueNetwork B hc l s)
          (fun e=>sourceConjugateAxis B.surface (cataloguePrimitive B hc l s e) b) d u : ℂ)) t).re /
          (primitiveDartLift B.surface (catalogueNetwork B hc l s)
            (fun e=>sourceConjugateAxis B.surface (cataloguePrimitive B hc l s e) b) d t).im| ≤
        (catalogueNetwork B hc l s).finish d.1-(catalogueNetwork B hc l s).start d.1 := by
  have hg:=nativeGraphDart_lift_original B hc l s z hz (catalogueNetwork B hc l s)
    (catalogueNetwork_support B hc l s) hNon d g hgD hgP
  exact actual_family_dart_lift_flux B hc l (catalogueTuple B s) (catalogueTuple_injective B s) d g hg

end WP.V5.Stage1.DartMetric
