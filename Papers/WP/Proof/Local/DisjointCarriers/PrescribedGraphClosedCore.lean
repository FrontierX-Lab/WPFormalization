import Papers.WP.Proof.Local.DisjointCarriers.GraphSeamClosedReturns
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphGeometry
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Chamber

/-! Closed-core returns on the original graph require at most one of the
named prescribed seam identifications. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.CoreCover
open WP.V5.GenuineChildCut WP.Geometry.HyperbolicModel.ConvexDomain GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

namespace PrescribedGraphFrames

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)

theorem placedInterior_closure (v : Fin D.components) :
    closure (placedInterior (ρ := ρ) q v) =
      (Homeomorph.smul (q v)) '' coreDomain (ρ v).val.hom.range := by
  obtain ⟨o,ho⟩ := (ρ v).property.core_interior_nonempty
  unfold placedInterior
  change closure ((Homeomorph.smul (q v)) '' interior (coreDomain (ρ v).val.hom.range)) = _
  rw [← (Homeomorph.smul (q v)).image_closure,
    WP.V5.Stage1.CoreDoubleSeam.closure_interior_domain _
      (coreDomain_closed _) (coreDomain_convex _) o ho]

/-- Each original closed halfplane and its transported marked lifts give
exactly the stronger separation needed at the closed-core boundary. -/
theorem nativeClosedHalfplaneSeparation : ClosedHalfplaneSeparation (F.nativeGeometry q) where
  core_exterior e := by
    change Disjoint (closure (placedInterior (ρ := ρ) q (D.edgeVertex e))) (F.placedExterior q e)
    rw [placedInterior_closure]
    apply Set.disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ hp
    have hp' : y ∈ F.rawExterior e := (Homeomorph.smul (q (D.edgeVertex e))).injective.mem_set_image.mp hp
    exact (F.inward e.1 e.2 y hy).not_gt hp'
  precise := F.placedExterior_closed_precise q

/-- The precise closed-core return on the same group and placement as the
original discrete graph. The resulting word crosses at most one literal
prescribed cuff. -/
theorem actual_graph_closed_core_return_of_identity_routes
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    {a b : Fin D.components} {g : PSL2} (hg : g ∈ generated (F.nativeAlgebra q))
    {z : ℍ} (hz : z ∈ (Homeomorph.smul (q b)) '' coreDomain (ρ b).val.hom.range)
    (hgz : g • z ∈ (Homeomorph.smul (q a)) '' coreDomain (ρ a).val.hom.range) :
    ∃ w : Word (F.nativeAlgebra q) a b, w.eval = g ∧ w.crossings ≤ 1 := by
  have h₁ : z ∈ closure ((F.nativeGeometry q).interior b) := by
    change z ∈ closure (placedInterior (ρ := ρ) q b)
    rwa [placedInterior_closure]
  have h₂ : g • z ∈ closure ((F.nativeGeometry q).interior a) := by
    change g • z ∈ closure (placedInterior (ρ := ρ) q a)
    rwa [placedInterior_closure]
  exact exists_short_route_of_closed_return (F.nativeGeometry q) (F.nativeClosedHalfplaneSeparation q)
    hConnect hg h₁ h₂

end PrescribedGraphFrames
end WP.V5.Stage1.DisjointCarriers
