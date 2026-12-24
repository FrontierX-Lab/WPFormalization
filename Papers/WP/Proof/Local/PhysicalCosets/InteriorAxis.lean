import Papers.WP.Proof.Local.CyclicCosets.UniqueVertex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.PhysicalCosets
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CommonVertex WP.V5.Local.RootClosed WP.V5.Local.CyclicCosets
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  {m : ℕ} (tau : Fin m → B.curves.Primitive)
  (hs : IsSimpleCut (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)))
  (Y : Set B.surface.Point) (hAvoid : ∀ i, Disjoint Y (B.curves.trace (tau i)))
  (r : PSLAxis (sourceGroup B.surface h))
  (hInside : B.curves.trace (B.curves.classOf (axisToSource B.surface hc h r)) ⊆ Y)

include hc hs hAvoid hInside

/-- An actual axial primitive whose WHOLE physical trace is inside a set
avoiding the actual cut cannot fix both ends of a cut-tree edge. Simplicity
of that interior primitive is irrelevant; no nonsimple/cyclic branch is
assumed. -/
theorem interior_axis_not_fix_edge
    (c d : Vertex (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)))
    (hadj : (dualGraph (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i))).Adj c d)
    (hcFix : r.deck ∈ componentStabilizer (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)) c)
    (hdFix : r.deck ∈ componentStabilizer (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)) d) : False := by
  obtain ⟨_,_,_,hEdge,_⟩ := CutTree.Classical.dual_cut_tree _ _ hs
  obtain ⟨i,g,hEq⟩ := hEdge c d hadj
  have hr : r.deck ∈ edgeStabilizer _ _ c d := ⟨hcFix,hdFix⟩
  rw [hEq] at hr
  let b := g*(sourceCurveAxis B.surface B.curves h (tau i)).deck*g⁻¹
  have hrZ : (r.deck : PSL2) ∈ Subgroup.zpowers (b : PSL2) := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hr
    exact Subgroup.mem_zpowers_iff.mpr ⟨n,congrArg (fun a : Deck (sourceGroup B.surface h) => (a : PSL2)) hn⟩
  have hp := (native_primitive_iff_psl _ _).mp (axis_native_primitive _ r)
  have he : pslConjugateOrInverse (sourceCurveAxis B.surface B.curves h (tau i)).deck r.deck := by
    refine ⟨g,?_⟩
    rcases WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse _ b.property hp hrZ with he | he
    · exact Or.inl (Subtype.ext he)
    · right
      have hri : r.deck=b⁻¹ := Subtype.ext he
      calc
        r.deck=b⁻¹ := hri
        _=g*(sourceCurveAxis B.surface B.curves h (tau i)).deck⁻¹*g⁻¹ := by
          change (g*(sourceCurveAxis B.surface B.curves h (tau i)).deck*g⁻¹)⁻¹=_
          simp only [mul_inv_rev,inv_inv,mul_assoc]
  have hClass := (B.curves.class_eq_iff
    (axisToSource B.surface hc h (sourceCurveAxis B.surface B.curves h (tau i)))
    (axisToSource B.surface hc h r)).mpr ((conjugacy_transport B.surface h _ _).mp he)
  rw [sourceCurveAxis_class B.surface hc h B.curves (tau i)] at hClass
  have hDisj := hAvoid i
  rw [hClass] at hDisj
  have hpTrace : B.surface.project (r.axis 0) ∈ B.curves.trace
      (B.curves.classOf (axisToSource B.surface hc h r)) := by
    have ht := B.curves.trace_class (axisToSource B.surface hc h r)
    change B.curves.trace (B.curves.classOf (axisToSource B.surface hc h r))=
      B.surface.project '' range r.axis at ht
    rw [ht]
    exact ⟨r.axis 0,mem_range_self 0,rfl⟩
  exact Set.disjoint_left.mp hDisj (hInside hpTrace) hpTrace

/-- One genuine physical interior axial primitive determines its actual
cut-tree vertex uniquely, including when the based tuple group is cyclic. -/
theorem interior_axis_common_vertex_unique
    (c d : Vertex (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)))
    (hcFix : r.deck ∈ componentStabilizer (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)) c)
    (hdFix : r.deck ∈ componentStabilizer (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)) d) : c=d := by
  by_contra hne
  obtain ⟨hT,hAdj,_,_,_⟩ := CutTree.Classical.dual_cut_tree _ _ hs
  obtain ⟨z,hcz,hFixed⟩ := first_neighbor_fixed _ hT c d hne
  have hrz := hFixed (actionGraphIso _ _ r.deck hAdj) hcFix hdFix
  exact interior_axis_not_fix_edge B hc h tau hs Y hAvoid r hInside c z hcz hcFix hrz

end WP.V5.Local.PhysicalCosets
