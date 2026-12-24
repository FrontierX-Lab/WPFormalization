import Papers.WP.Proof.Local.PhysicalCosets.Unique

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Stage1.CarrierNormalizer
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.RootClosed WP.V5.Local.PhysicalCosets
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

/-- One physical interior primitive suffices for self-normalization of the
actual cut component containing its axis. Neither simplicity of that
primitive nor noncyclicity of its generated subgroup is assumed. -/
theorem component_normalizer_eq_of_interior_axis
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
    {m : ℕ} (tau : Fin m → B.curves.Primitive)
    (hs : IsSimpleCut (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)))
    (Y : Set B.surface.Point) (hAvoid : ∀ i, Disjoint Y (B.curves.trace (tau i)))
    (r : PSLAxis (sourceGroup B.surface h))
    (hInside : B.curves.trace (B.curves.classOf (axisToSource B.surface hc h r)) ⊆ Y)
    (c : Vertex (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)))
    (hr : r.deck ∈ componentStabilizer (sourceGroup B.surface h)
      (fun i => sourceCurveAxis B.surface B.curves h (tau i)) c) :
    Subgroup.normalizer (componentStabilizer (sourceGroup B.surface h)
      (fun i => sourceCurveAxis B.surface B.curves h (tau i)) c) =
      componentStabilizer (sourceGroup B.surface h)
        (fun i => sourceCurveAxis B.surface B.curves h (tau i)) c := by
  let _ : MulAction (Deck (sourceGroup B.surface h))
      (Vertex (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i))) :=
    vertexMulAction (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i))
  apply le_antisymm ?_ Subgroup.le_normalizer
  intro g hg
  have hrc : (g⁻¹*r.deck*g) • c = c := (Subgroup.mem_normalizer_iff''.mp hg r.deck).mp hr
  have hrg : r.deck • (g • c) = g • c := by
    calc
      _ = g • ((g⁻¹*r.deck*g) • c) := by simp only [mul_smul,smul_inv_smul]
      _ = g • c := congrArg (fun v => g • v) hrc
  exact (interior_axis_common_vertex_unique B hc h tau hs Y hAvoid r hInside c (g • c) hr hrg).symm

end WP.V5.Stage1.CarrierNormalizer
