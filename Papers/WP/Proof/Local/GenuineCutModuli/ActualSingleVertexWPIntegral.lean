import Papers.WP.Proof.Local.GenuineCutModuli.ActualSingleVertexOrbitCount
import Papers.WP.Proof.Local.GenuineCutModuli.ActualEmptyComplementLaw
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! Measurability and the exact K.11 WP integral on every connected cut type. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w z

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Critical.DisjointPants
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups

open WP.V5.Stage1.OriginalIntersections
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B0 : SourceBundle A AC.complete_domain}
  (W0 : ClassicalWPSource B0) (D : ClassicalBorderedSlices W0)
  {g n k : ℕ} (o : PantsStarOrbit T g n k) (hg : 2 ≤ g) (hn : 2 * k ≤ n)

open WP.V5.Stage1.CoherentLift WP.V5.GenuineChildCut
open WP.V5.Stage1.MovingEdgeBoundaryCost WP.V5.Stage1.TrueCutExpectation

set_option maxHeartbeats 2200000 in
-- Resolve the matching of labels for every representing lift of the actual WP point.
theorem fixed_border_single_vertex_orbit_law (RG : MulticurveRestrictionGeometry G H T)
    (hk : 1 ≤ k) (s : PositiveOldLengths k)
    (glue : G.Moduli g (n - k) (markedComplementLengths hn s) → FixedBorderPantsPoint o)
    (hread : ∀ Y, ReadsFixedWPComplement AC Cuts W0 D o hg hn s Y (glue Y))
    {r : ℕ} (a : T.Orbit g (n - k) r) (ha : (T.cut a).components = 1) (b : ℝ) :
    Measurable (fun Y => fixedBorderOrbitSimplexCount AC Cuts o hn (glue Y) a b) ∧
    (0 ≤ b → (∫⁻ Y, fixedBorderOrbitSimplexCount AC Cuts o hn (glue Y) a b
      ∂markedComplementWP hn s) =
      conditionalComplementOrbitIntegral T a (show k ≤ n - k by omega) s.val b) := by
  by_cases h : r = 0
  · subst r
    exact fixed_border_empty_orbit_law AC Cuts o hg hn hk s glue a b
  let st : Stable g (n - k) := by unfold Stable; omega
  let S := W0.typeData g (n - k) st
  let L := markedComplementLengths hn s
  let hr : k ≤ n - k := by omega
  let hL := activeBoundaryLengths_nonneg hr s.val (fun i => (s.property i).le)
  let R := S.reference.val
  let l := classicalLift (Deck R) R.property.2
  let : DiscreteTopology l.group := classicalLift_discrete (Deck R) R.property.2
  let : IsCancelSMul l.group ℍ := classicalLift_free (Deck R) R.property.2
  obtain ⟨count,hmeas,hint,hcount⟩ := exists_placed_ordered_descriptor_law.{u, v, w, u, w, z}
    W0 D T a st (by omega) ⟨0,by omega⟩ hr s.val (fun i => (s.property i).le) l b
  have heq : (fun Y => fixedBorderOrbitSimplexCount AC Cuts o hn (glue Y) a b) = count := by
    funext Y
    obtain ⟨ρ,C,q,hY,_,hp,_⟩ := hread Y
    let Γ := BorderedWP.markedImage ρ
    let m := classicalLift (Deck Γ) Γ.property.2
    let : DiscreteTopology m.group := classicalLift_discrete (Deck Γ) Γ.property.2
    let : IsCancelSMul m.group ℍ := classicalLift_free (Deck Γ) Γ.property.2
    let Q := (Cuts.cut o.val (glue Y).1 (glue Y).2.val (glue Y).2.property).piece
      ((pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1)))
    have hrw := hcount Y ρ hY m Q.model C
    exact (single_vertex_direct_count AC Cuts o hn S l ρ RG m
      ((D.typeSource g (n - k) st).family.action L hL) (glue Y) C q hp a ha b).trans hrw.symm
  rw [heq]
  exact ⟨hmeas,fun _ => hint⟩

end WP.V5.Stage1.LiteralCutTransplant
