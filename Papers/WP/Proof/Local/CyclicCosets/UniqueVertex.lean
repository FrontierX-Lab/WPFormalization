import Papers.WP.Proof.Local.CyclicCosets.ClassDictionary

/-! One actual ambient-primitive NONSIMPLE axis already excludes an edge
stabilizer, even when its original tuple subgroup is cyclic. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CyclicCosets
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.RootClosed
open WP.V5.Local.CutTree WP.V5.Local.CommonVertex
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
  {m : ℕ} (tau : Fin m → B.curves.Primitive)
  (hSimple : ∀ i, SimpleTrace B (tau i))
  (hs : IsSimpleCut (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)))
  (r : PSLAxis (sourceGroup B.surface h)) (hNS : ¬SimpleTrace B (B.curves.classOf (axisToSource B.surface hc h r)))
include hc hSimple hs hNS

theorem nonsimple_axis_not_fix_edge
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
      have hri : r.deck = b⁻¹ := Subtype.ext he
      calc
        r.deck = b⁻¹ := hri
        _ = g*(sourceCurveAxis B.surface B.curves h (tau i)).deck⁻¹*g⁻¹ := by
          change (g*(sourceCurveAxis B.surface B.curves h (tau i)).deck*g⁻¹)⁻¹ = _
          simp only [mul_inv_rev,inv_inv,mul_assoc]
  have hClass := (B.curves.class_eq_iff
    (axisToSource B.surface hc h (sourceCurveAxis B.surface B.curves h (tau i)))
    (axisToSource B.surface hc h r)).mpr ((conjugacy_transport B.surface h _ _).mp he)
  rw [sourceCurveAxis_class B.surface hc h B.curves (tau i)] at hClass
  exact hNS (hClass ▸ hSimple i)

theorem nonsimple_axis_common_vertex_unique
    (c d : Vertex (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)))
    (hcFix : r.deck ∈ componentStabilizer (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)) c)
    (hdFix : r.deck ∈ componentStabilizer (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)) d) : c = d := by
  by_contra hne
  obtain ⟨hT,hAdj,_,_,_⟩ := CutTree.Classical.dual_cut_tree _ _ hs
  obtain ⟨z,hcz,hFixed⟩ := first_neighbor_fixed _ hT c d hne
  have hrz := hFixed (actionGraphIso _ _ r.deck hAdj) hcFix hdFix
  exact nonsimple_axis_not_fix_edge B hc h tau hSimple hs r hNS c z hcz hcFix hrz

theorem normalizer_eq_of_contains_nonsimple_axis
    (c : Vertex (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)))
    (hr : r.deck ∈ componentStabilizer (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)) c) :
    Subgroup.normalizer (componentStabilizer (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)) c) =
      componentStabilizer (sourceGroup B.surface h) (fun i => sourceCurveAxis B.surface B.curves h (tau i)) c := by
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
  exact (nonsimple_axis_common_vertex_unique B hc h tau hSimple hs r hNS c (g • c) hr hrg).symm

end WP.V5.Local.CyclicCosets
