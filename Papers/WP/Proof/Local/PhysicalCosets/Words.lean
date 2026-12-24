import Papers.WP.Proof.Local.PhysicalCosets.InteriorAxis
import Papers.WP.Proof.Local.RootClosed.Vertex
import Papers.WP.Proof.Local.CarrierWords.Tuple

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.PhysicalCosets
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.RootClosed WP.V5.Local.CarrierWords WP.V5.Local.TupleAnnular
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry WP.External.ShortFillingGeometry

/-- One actual physical interior axial WORD suffices for common-vertex
uniqueness of the whole tuple subgroup. Its ordinary primitive root fixes
both vertices by PROVED actual cut stabilizer root closure. No primitivity,
injectivity, noncyclicity or positive-arity assumption on the tuple is added. -/
theorem interior_word_common_vertex_unique (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) {m : ℕ}
    (tau : Fin m → B.curves.Primitive)
    (hs : IsSimpleCut (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)))
    (Y : Set B.surface.Point) (hAvoid : ∀ i, Disjoint Y (B.curves.trace (tau i)))
    {j : ℕ} (a : Fin j → PSL2) (E : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (w : axialWords (shortBasedWords a))
    (hInside : B.curves.trace (closedWordClass B.surface hc h B.curves (shortBasedWords a) E w) ⊆ Y)
    (c d : Vertex (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)))
    (hcCarry : tupleGeneratedGroup a ≤
      (componentStabilizer (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)) c).map
        (sourceGroup B.surface h).val.group.subtype)
    (hdCarry : tupleGeneratedGroup a ≤
      (componentStabilizer (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)) d).map
        (sourceGroup B.surface h).val.group.subtype) : c=d := by
  have hWord := shortBasedWords_mem_generated a w.val (Finset.mem_filter.mp w.property).1
  have hRoot (v : Vertex (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)))
      (hv : tupleGeneratedGroup a ≤ (componentStabilizer (sourceGroup B.surface h)
        (fun i => sourceCurveAxis B.surface B.curves h (tau i)) v).map (sourceGroup B.surface h).val.group.subtype) :
      (E w).root.deck ∈ componentStabilizer (sourceGroup B.surface h)
        (fun i => sourceCurveAxis B.surface B.curves h (tau i)) v := by
    have hPow : (E w).root.deck^(E w).multiplicity ∈ componentStabilizer (sourceGroup B.surface h)
        (fun i => sourceCurveAxis B.surface B.curves h (tau i)) v := by
      obtain ⟨b,hb,he⟩ := Subgroup.mem_map.mp (hv hWord)
      have heD : b=(E w).root.deck^(E w).multiplicity := Subtype.ext (he.trans (E w).power_eq.symm)
      exact heD ▸ hb
    exact componentStabilizer_root_closed _ _ hs v (E w).root.deck (E w).multiplicity
      (E w).multiplicity_pos hPow
  exact interior_axis_common_vertex_unique B hc h tau hs Y hAvoid (E w).root hInside c d
    (hRoot c hcCarry) (hRoot d hdCarry)

end WP.V5.Local.PhysicalCosets
