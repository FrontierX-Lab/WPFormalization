import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshDistortion
import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshEdge
/-! The global realization built by minimizing the squared distances at barycentric weights. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

open Filter _root_.Topology

open private reference_triangle_compact continuous_global_triangle_weight from
  Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledTriangulationFaces

namespace Net

variable {X V : Type*} [MetricSpace X] {δ ε : ℝ} {F : Frame X δ ε}
variable {N : Net F V} {w : V → ℝ} {x y z : X} {i j k l : V} {s t : ℝ}

def vertices (N : Net F V) (w : V → ℝ) : N.Face w → Fin 3 → V := Face.vertex

abbrev Realization (N : Net F V) (w : V → ℝ) :=
  ↥(triangleRealization (N.vertices w))

def parameter (T : N.Face w) (p : referenceTriangle) : N.Realization w :=
  ⟨faceVertexWeight T.vertex p.val, mem_iUnion.mpr ⟨T, p, rfl⟩⟩

theorem parameter_continuous (T : N.Face w) : Continuous (parameter T) :=
  (continuous_global_triangle_weight T.vertex).subtype_mk _

theorem parameter_surj (a : N.Realization w) : ∃ T p, parameter T p = a := by
  obtain ⟨T, p, hp⟩ := mem_iUnion.mp a.property
  exact ⟨T, p, Subtype.ext hp⟩

theorem compact (N : Net F V) (w : V → ℝ) [Finite V] : CompactSpace (N.Realization w) := by
  let : CompactSpace referenceTriangle := isCompact_iff_compactSpace.mp reference_triangle_compact
  exact isCompact_iff_compactSpace.mp
    (isCompact_iUnion (fun T : N.Face w =>
      isCompact_range (continuous_global_triangle_weight T.vertex)))

variable [Fintype V] [CompactSpace X] [Nonempty X]

theorem Face.point_continuous (T : N.Face w) (hw : Good w) : Continuous T.point := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (Eventually.of_forall fun q => T.point_forward hw q p) ?_
  have h : Continuous (fun q : referenceTriangle => 320 * δ * refDist q p) := by
    unfold refDist
    fun_prop
  simpa [refDist] using h.continuousAt (x := p) |>.tendsto

def physical (N : Net F V) (w : V → ℝ) (a : N.Realization w) : X := N.minimum a.val

theorem continuous_physical (N : Net F V) (hw : Good w) : Continuous (N.physical w) := by
  let : CompactSpace referenceTriangle := isCompact_iff_compactSpace.mp reference_triangle_compact
  let g : N.Face w → referenceTriangle → N.Realization w × X :=
    fun T p => (parameter T p, T.point p)
  have he : Function.graph (N.physical w) = ⋃ T, range (g T) := by
    ext ⟨a, x⟩
    rw [Function.mem_graph]
    constructor
    · intro h
      obtain ⟨T, p, rfl⟩ := parameter_surj a
      exact mem_iUnion.mpr ⟨T, p, Prod.ext rfl h⟩
    · intro h
      obtain ⟨T, p, he⟩ := mem_iUnion.mp h
      have ha : parameter T p = a := congrArg Prod.fst he
      have hx : T.point p = x := congrArg Prod.snd he
      rw [← ha]
      exact hx
  apply continuous_of_isClosed_graph
  rw [he]
  exact isClosed_iUnion_of_finite fun T =>
    (isCompact_range ((parameter_continuous T).prodMk (T.point_continuous hw))).isClosed

theorem bijective_physical (hw : Good w) (hs : N.protectedSites w) :
    Function.Bijective (N.physical w) := by
  constructor
  · intro a b he
    obtain ⟨T, p, rfl⟩ := parameter_surj a
    obtain ⟨S, q, rfl⟩ := parameter_surj b
    exact Subtype.ext ((T.mass p).minimum_injective (S.mass q) hw hs he)
  · intro x
    obtain ⟨T, p, he⟩ := cover_surface hw hs x
    exact ⟨parameter T p, he⟩

def realization (hw : Good w) (hs : N.protectedSites w) : N.Realization w ≃ₜ X :=
  let := N.compact w
  let e := Equiv.ofBijective (N.physical w) (bijective_physical hw hs)
  Continuous.homeoOfEquivCompactToT2 (f := e) (N.continuous_physical hw)

theorem realized (hw : Good w) (hs : N.protectedSites w) (T : N.Face w) (p : referenceTriangle) :
    realizedTriangleFace (N.vertices w) (realization hw hs) T p = T.point p := rfl

omit [Fintype V] [CompactSpace X] [Nonempty X] in
theorem edge_mem (T : N.Face w) (h : s(i, j) ∈ range (triangleEdges T.vertex)) :
    i ≠ j ∧ i ∈ T.set ∧ j ∈ T.set := by
  have hm (a b : Fin 3) (hab : a ≠ b) (he : s(T.vertex a, T.vertex b) = s(i, j)) :
      i ≠ j ∧ i ∈ T.set ∧ j ∈ T.set := by
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨T.injective.ne hab, T.mem a, T.mem b⟩
    · exact ⟨T.injective.ne hab.symm, T.mem b, T.mem a⟩
  obtain ⟨r, hr⟩ := h
  fin_cases r
  · exact hm 0 1 (by decide) hr
  · exact hm 1 2 (by decide) hr
  · exact hm 2 0 (by decide) hr

omit [Fintype V] [CompactSpace X] [Nonempty X] in
open _root_.Classical in
theorem incidence [Fintype (N.Face w)] (hw : Good w) (hs : N.protectedSites w)
    (e : Sym2 V) :
    ((Finset.univ : Finset (N.Face w)).filter
      (fun T => e ∈ range (triangleEdges (N.vertices w T)))).card ≤ 2 := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    by_cases hij : i = j
    · have he (T : N.Face w) : ¬ s(i, j) ∈ range (triangleEdges (N.vertices w T)) :=
        fun h => (edge_mem T h).1 hij
      simp [he]
    · exact Face.edge_count hw hs hij _ (fun T h => (edge_mem T (Finset.mem_filter.mp h).2).2)

end Net
end WP.V5.Spectral.PlanarCutoffs.Mesh
