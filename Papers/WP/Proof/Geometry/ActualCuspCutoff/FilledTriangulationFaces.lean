import Papers.WP.Proof.Geometry.ActualCuspCutoff.AffineFaceGluing

/-! The standard geometric realization of a finite triangular complex,
with the barycentric coordinates of the original affine interpolant.
A homeomorphism from that realization supplies its genuine face maps. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Set MeasureTheory
open scoped Classical BigOperators ENNReal

namespace WP.V5.Spectral.PlanarCutoffs

variable {X I V : Type*} [TopologicalSpace X]

/-- The usual realization of the triangular complex inside its global
vertex coordinates, with all common faces already identified. -/
def triangleRealization (verts : I → Fin 3 → V) : Set (V → ℝ) :=
  ⋃ i, range (fun p : referenceTriangle => faceVertexWeight (verts i) p.val)

/-- The chart of an individual face on the very same surface as the
global triangulating homeomorphism. -/
def realizedTriangleFace (verts : I → Fin 3 → V) (H : triangleRealization verts ≃ₜ X)
    (i : I) (p : referenceTriangle) : X :=
  H ⟨faceVertexWeight (verts i) p.val, mem_iUnion.mpr ⟨i,p,rfl⟩⟩

private theorem reference_triangle_compact : IsCompact referenceTriangle := by
  have hClosed : IsClosed referenceTriangle :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (continuous_fst.div_const _) continuous_snd).inter
        (isClosed_le continuous_snd (continuous_const.sub (continuous_fst.div_const _))))
  have hBound : referenceTriangle ⊆ Icc (0,0) (Real.sqrt 3/2,1) := by
    intro p hp
    rcases hp with ⟨⟨hy₀,hy₁⟩,hx₀,hx₁⟩
    have h : 0 ≤ p.1/Real.sqrt 3 := div_nonneg hy₀ (Real.sqrt_nonneg _)
    exact ⟨⟨hy₀,h.trans hx₀⟩,⟨hy₁,hx₁.trans (sub_le_self _ h)⟩⟩
  exact isCompact_Icc.of_isClosed_subset hClosed hBound

private theorem continuous_global_triangle_weight (verts : Fin 3 → V) :
    Continuous (fun p : referenceTriangle => faceVertexWeight verts p.val) := by
  apply continuous_pi
  intro v
  unfold faceVertexWeight
  apply continuous_finsetSum
  intro j _
  by_cases h : verts j = v
  · simp only [h,ite_true]
    fin_cases j <;> simp [referenceBarycentric] <;> fun_prop
  · simp only [h,ite_false]
    exact continuous_const

theorem realized_triangle_face_continuous (verts : I → Fin 3 → V)
    (H : triangleRealization verts ≃ₜ X) (i : I) :
    Continuous (realizedTriangleFace verts H i) :=
  H.continuous.comp ((continuous_global_triangle_weight (verts i)).subtype_mk _)

/-- No extra closedness premise is required for the actual faces of a
triangulating homeomorphism. -/
theorem realized_triangle_face_closed [T2Space X] (verts : I → Fin 3 → V)
    (H : triangleRealization verts ≃ₜ X) (i : I) :
    IsClosed (range (realizedTriangleFace verts H i)) := by
  let _ : CompactSpace referenceTriangle := isCompact_iff_compactSpace.mp reference_triangle_compact
  exact (isCompact_range (realized_triangle_face_continuous verts H i)).isClosed

theorem realized_triangle_faces_cover (verts : I → Fin 3 → V)
    (H : triangleRealization verts ≃ₜ X) :
    (⋃ i, range (realizedTriangleFace verts H i)) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨⟨w,hw⟩,rfl⟩ := H.surjective x
  obtain ⟨i,p,hp⟩ := mem_iUnion.mp hw
  exact mem_iUnion.mpr ⟨i,p, congrArg H (Subtype.ext hp)⟩

/-- The actual affine values at a common point use exactly the same
global barycentric weights. -/
theorem realized_triangles_match_barycentric (verts : I → Fin 3 → V)
    (H : triangleRealization verts ≃ₜ X) {i j : I} {p q : referenceTriangle}
    (h : realizedTriangleFace verts H i p = realizedTriangleFace verts H j q) :
    ∀ v, faceVertexWeight (verts i) p.val v = faceVertexWeight (verts j) q.val v := by
  have he : faceVertexWeight (verts i) p.val = faceVertexWeight (verts j) q.val :=
    congrArg Subtype.val (H.injective h)
  exact congrFun he

private theorem reference_barycentric_sum (p : ℝ × ℝ) :
    ∑ i, referenceBarycentric p i = 1 := by
  rw [Fin.sum_univ_three]
  simp [referenceBarycentric]
  ring

private theorem face_vertex_weight_sum [Fintype V] (verts : Fin 3 → V) (p : ℝ × ℝ) :
    ∑ v, faceVertexWeight verts p v = 1 := by
  unfold faceVertexWeight
  rw [Finset.sum_comm]
  have h (j : Fin 3) : (∑ v : V, if verts j=v then referenceBarycentric p j else 0) =
      referenceBarycentric p j := by
    rw [Finset.sum_eq_single (verts j)]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  simp_rw [h]
  exact reference_barycentric_sum p

private theorem mem_vertices_of_nonzero_weight (verts : Fin 3 → V) (p : ℝ × ℝ) (v : V)
    (hv : faceVertexWeight verts p v ≠ 0) : ∃ a, verts a = v := by
  by_contra! h
  exact hv (by simp [faceVertexWeight,h])

/-- Intersecting actual closed faces share a vertex. This compatibility
is obtained from their common realization and feeds the graph-ball proof. -/
theorem realized_triangles_intersect_at_common_vertex [Fintype V] (verts : I → Fin 3 → V)
    (H : triangleRealization verts ≃ₜ X) {i j : I}
    (h : (range (realizedTriangleFace verts H i) ∩ range (realizedTriangleFace verts H j)).Nonempty) :
    ∃ a b, verts i a = verts j b := by
  obtain ⟨x,⟨p,hp⟩,⟨q,hq⟩⟩ := h
  have hEq := realized_triangles_match_barycentric verts H (hp.trans hq.symm)
  have hx : ∃ v, faceVertexWeight (verts i) p.val v ≠ 0 := by
    by_contra! hZero
    have hh := face_vertex_weight_sum (verts i) p.val
    simp [hZero] at hh
  obtain ⟨v,hv⟩ := hx
  obtain ⟨a,ha⟩ := mem_vertices_of_nonzero_weight (verts i) p.val v hv
  obtain ⟨b,hb⟩ := mem_vertices_of_nonzero_weight (verts j) q.val v ((hEq v) ▸ hv)
  exact ⟨a,b,ha.trans hb.symm⟩


private def referenceTriangleVertex (j : Fin 3) : referenceTriangle :=
  ⟨![(0,0),(0,1),(Real.sqrt 3/2,1/2)] j, by
    have hS : 0 < Real.sqrt (3:ℝ) := by positivity
    have hDiv : Real.sqrt 3/2/Real.sqrt 3 = 1/2 := by field_simp
    fin_cases j <;> norm_num [referenceTriangle,hDiv,hS.le] <;> try positivity⟩

private theorem reference_triangle_vertex_weights (j k : Fin 3) :
    referenceBarycentric (referenceTriangleVertex j).val k = if k = j then 1 else 0 := by
  have hS : Real.sqrt (3:ℝ) ≠ 0 := by positivity
  have hDiv : Real.sqrt 3/2/Real.sqrt 3 = 1/2 := by field_simp
  have hDiv' : 2*(Real.sqrt 3/2)/Real.sqrt 3 = 1 := by field_simp
  fin_cases j <;> fin_cases k <;> norm_num [referenceTriangleVertex,referenceBarycentric,hDiv,hDiv']

private theorem reference_triangle_vertex_global_weight (verts : Fin 3 → V) (j : Fin 3) :
    faceVertexWeight verts (referenceTriangleVertex j).val = fun v => if verts j = v then 1 else 0 := by
  funext v
  unfold faceVertexWeight
  rw [Finset.sum_eq_single j]
  · rw [reference_triangle_vertex_weights]
    simp
  · intro k _ hk
    rw [reference_triangle_vertex_weights]
    simp [hk]
  · simp

/-- The physical vertex map obtained by applying the triangulation to
the global unit vector at that vertex. -/
def realizedTriangleVertex (verts : I → Fin 3 → V) (H : triangleRealization verts ≃ₜ X)
    (hCoverVertices : ∀ v, ∃ i j, verts i j = v) (v : V) : X :=
  H ⟨fun w => if v = w then 1 else 0, by
    obtain ⟨i,j,rfl⟩ := hCoverVertices v
    exact mem_iUnion.mpr ⟨i,referenceTriangleVertex j,
      reference_triangle_vertex_global_weight (verts i) j⟩⟩

theorem realized_triangle_vertices_on_face (verts : I → Fin 3 → V)
    (H : triangleRealization verts ≃ₜ X) (hCoverVertices : ∀ v, ∃ i j, verts i j = v)
    (i : I) (j : Fin 3) :
    realizedTriangleVertex verts H hCoverVertices (verts i j) ∈ range (realizedTriangleFace verts H i) :=
  ⟨referenceTriangleVertex j,congrArg H (Subtype.ext (reference_triangle_vertex_global_weight (verts i) j))⟩

/-- Strictly positive weights pick out the ordinary open triangular face. -/
def referenceTriangleInterior : Set referenceTriangle :=
  {p | ∀ j, 0 < referenceBarycentric p.val j}

theorem reference_triangle_interior_open : IsOpen referenceTriangleInterior := by
  rw [show referenceTriangleInterior = ⋂ j : Fin 3,
    {p : referenceTriangle | 0 < referenceBarycentric p.val j} by ext p; simp [referenceTriangleInterior]]
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_lt continuous_const
  fin_cases j <;> simp [referenceBarycentric] <;> fun_prop

private theorem realized_interior_collision (verts : I → Fin 3 → V)
    (H : triangleRealization verts ≃ₜ X)
    (hInjective : ∀ i, Function.Injective (verts i))
    (hDistinct : Function.Injective (fun i => Finset.univ.image (verts i)))
    {i j : I} {p q : referenceTriangle} (hp : p ∈ referenceTriangleInterior)
    (h : realizedTriangleFace verts H i p = realizedTriangleFace verts H j q) : i = j := by
  apply hDistinct
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_image.mpr
    have hW : faceVertexWeight (verts i) p.val (verts i a) = referenceBarycentric p.val a := by
      unfold faceVertexWeight
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        rw [ite_eq_right (fun h => hb (hInjective i h))]
      · simp
    have hv' : faceVertexWeight (verts j) q.val (verts i a) ≠ 0 := by
      rw [←realized_triangles_match_barycentric verts H h, hW]
      exact (hp a).ne'
    obtain ⟨b,hb⟩ := mem_vertices_of_nonzero_weight (verts j) q.val (verts i a) hv'
    exact ⟨b,Finset.mem_univ _,hb⟩
  · rw [Finset.card_image_of_injective _ (hInjective j),Finset.card_image_of_injective _ (hInjective i)]

/-- Inside a non-repeated actual triangular face, positivity of all
local weights characterizes an open subset of the original surface. -/
theorem realized_triangle_interior_open [T2Space X] [Finite I]
    (verts : I → Fin 3 → V) (H : triangleRealization verts ≃ₜ X)
    (hInjective : ∀ i, Function.Injective (verts i))
    (hDistinct : Function.Injective (fun i => Finset.univ.image (verts i)))
    (i : I) :
    IsOpen (realizedTriangleFace verts H i '' referenceTriangleInterior) := by
  let e := realizedTriangleFace verts H
  let U := e i '' referenceTriangleInterior
  let K := (⋃ j : {j // j ≠ i}, range (e j.val)) ∪ e i '' referenceTriangleInteriorᶜ
  have hEq : Uᶜ = K := by
    ext x
    constructor
    · intro hx
      have h := realized_triangle_faces_cover verts H
      obtain ⟨j,p,hp⟩ := mem_iUnion.mp (h.symm ▸ (mem_univ x))
      by_cases hj : j = i
      · subst j
        exact Or.inr ⟨p,fun h => hx ⟨p,h,hp⟩,hp⟩
      · exact Or.inl (mem_iUnion.mpr ⟨⟨j,hj⟩,p,hp⟩)
    · rintro (h|h) ⟨p,hp,rfl⟩
      · obtain ⟨j,q,hq⟩ := mem_iUnion.mp h
        exact j.property ((realized_interior_collision verts H hInjective hDistinct hp hq.symm).symm)
      · obtain ⟨q,hq,hEq⟩ := h
        have hf : Function.Injective (e i) := by
          intro p q h
          have hW := realized_triangles_match_barycentric verts H h
          have hB (j : Fin 3) :
              referenceBarycentric p.val j = referenceBarycentric q.val j := by
            have hAt (z : referenceTriangle) :
                faceVertexWeight (verts i) z.val (verts i j) = referenceBarycentric z.val j := by
              unfold faceVertexWeight
              rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hk
                rw [ite_eq_right (fun h => hk (hInjective i h))]
              · simp
            rw [←hAt p,←hAt q,hW]
          have hs : p.val.1 = q.val.1 := by
            simpa [referenceBarycentric] using hB 2
          apply Subtype.ext
          apply Prod.ext hs
          have ht : p.val.2-p.val.1/Real.sqrt 3 = q.val.2-q.val.1/Real.sqrt 3 := by
            simpa [referenceBarycentric] using hB 1
          rw [hs] at ht
          exact sub_left_inj.mp ht
        exact hq ((hf hEq).symm ▸ hp)
  apply isClosed_compl_iff.mp
  change IsClosed Uᶜ
  rw [hEq]
  refine (isClosed_iUnion_of_finite fun (j : {j : I // j ≠ i}) => realized_triangle_face_closed verts H j.val).union ?_
  let _ : CompactSpace referenceTriangle := isCompact_iff_compactSpace.mp reference_triangle_compact
  exact ((reference_triangle_interior_open.isClosed_compl.isCompact).image
    (realized_triangle_face_continuous verts H i)).isClosed


theorem realized_triangle_interiors_disjoint (verts : I → Fin 3 → V)
    (H : triangleRealization verts ≃ₜ X)
    (hInjective : ∀ i, Function.Injective (verts i))
    (hDistinct : Function.Injective (fun i => Finset.univ.image (verts i))) :
    Pairwise (fun i j => Disjoint (realizedTriangleFace verts H i '' referenceTriangleInterior)
      (realizedTriangleFace verts H j '' referenceTriangleInterior)) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  rintro x ⟨p,hp,rfl⟩ ⟨q,_,hq⟩
  exact hne (realized_interior_collision verts H hInjective hDistinct hp hq.symm)

private theorem reference_barycentric_nonneg (p : referenceTriangle) (j : Fin 3) :
    0 ≤ referenceBarycentric p.val j := by
  obtain ⟨⟨hy₀,_⟩,hx₀,hx₁⟩ := p.property
  fin_cases j <;> simp [referenceBarycentric]
  · linarith
  · linarith
  · positivity

/-- All three sides are null in actual Lebesgue area on the reference
plane. The proof takes singleton sections along the sloping edges. -/
theorem reference_triangle_boundary_area_zero :
    (volume : Measure (ℝ × ℝ)) (Subtype.val '' referenceTriangleInteriorᶜ) = 0 := by
  have hGraph (f : ℝ → ℝ) (hf : Continuous f) :
      (volume : Measure (ℝ × ℝ)) {p | p.2 = f p.1} = 0 := by
    have hSet : MeasurableSet {p : ℝ × ℝ | p.2 = f p.1} :=
      (isClosed_eq continuous_snd (hf.comp continuous_fst)).measurableSet
    rw [Measure.volume_eq_prod,Measure.prod_apply hSet]
    have hh (y : ℝ) : Prod.mk y ⁻¹' {p : ℝ × ℝ | p.2 = f p.1} = {f y} := rfl
    simp_rw [hh,measure_singleton,lintegral_zero]
  let B₀ := ({0} : Set ℝ) ×ˢ (univ : Set ℝ)
  let B₁ := {p : ℝ × ℝ | p.2 = p.1/Real.sqrt 3}
  let B₂ := {p : ℝ × ℝ | p.2 = 1-p.1/Real.sqrt 3}
  have hB₀ : (volume : Measure (ℝ × ℝ)) B₀ = 0 := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]
  have hB₁ : (volume : Measure (ℝ × ℝ)) B₁ = 0 :=
    hGraph (fun t : ℝ => t/Real.sqrt 3) (by fun_prop)
  have hB₂ : (volume : Measure (ℝ × ℝ)) B₂ = 0 :=
    hGraph (fun t : ℝ => 1-t/Real.sqrt 3) (by fun_prop)
  refine measure_mono_null ?_ (measure_union_null (measure_union_null hB₀ hB₁) hB₂)
  rintro p ⟨q,hq,rfl⟩
  obtain ⟨j,hj⟩ : ∃ j, referenceBarycentric q.val j = 0 := by
    change ¬ (∀ j, 0 < referenceBarycentric q.val j) at hq
    obtain ⟨j,hj⟩ := not_forall.mp hq
    exact ⟨j,le_antisymm (le_of_not_gt hj) (reference_barycentric_nonneg q j)⟩
  fin_cases j
  · apply Or.inr
    change 1-q.val.2-q.val.1/Real.sqrt 3 = 0 at hj
    exact (by linarith : q.val.2 = 1-q.val.1/Real.sqrt 3)
  · apply Or.inl
    apply Or.inr
    change q.val.2-q.val.1/Real.sqrt 3 = 0 at hj
    exact (by linarith : q.val.2 = q.val.1/Real.sqrt 3)
  · apply Or.inl
    apply Or.inl
    change 2*q.val.1/Real.sqrt 3 = 0 at hj
    have h := (div_eq_zero_iff.mp hj).resolve_right (by positivity)
    exact ⟨by change q.val.1 = 0; linarith only [h],mem_univ _⟩

theorem reference_triangle_interior_area :
    (volume : Measure (ℝ × ℝ)) (Subtype.val '' referenceTriangleInterior) =
      ENNReal.ofReal (Real.sqrt 3/4) := by
  let e : referenceTriangle → ℝ × ℝ := Subtype.val
  have h : referenceTriangle = e '' referenceTriangleInterior ∪ e '' referenceTriangleInteriorᶜ := by
    rw [←image_union,union_compl_self]
    ext p
    simp [e]
  calc
    _ = (volume : Measure (ℝ × ℝ)) (e '' referenceTriangleInterior ∪ e '' referenceTriangleInteriorᶜ) :=
      (le_antisymm (measure_mono subset_union_left) (by
        refine (measure_union_le _ _).trans_eq ?_
        rw [reference_triangle_boundary_area_zero,add_zero]))
    _ = (volume : Measure (ℝ × ℝ)) referenceTriangle :=
      congrArg (fun s => (volume : Measure (ℝ × ℝ)) s) h.symm
    _ = _ := reference_triangle_area

/-- The open physical faces cover up to area zero. Only the ordinary
Lipschitz area comparison is used to transport the already proved null
reference boundary to the actual surface. -/
theorem realized_triangle_interiors_ae [Countable I] [MeasurableSpace X]
    (μ : Measure X) (verts : I → Fin 3 → V)
    (H : triangleRealization verts ≃ₜ X)
    (K : ℝ≥0∞)
    (hArea : ∀ i, μ (realizedTriangleFace verts H i '' referenceTriangleInteriorᶜ) ≤
      K * (volume : Measure (ℝ × ℝ)) (Subtype.val '' referenceTriangleInteriorᶜ)) :
    ∀ᵐ x ∂μ, ∃ i, x ∈ realizedTriangleFace verts H i '' referenceTriangleInterior := by
  apply ae_iff.mpr
  have hNull (i : I) : μ (realizedTriangleFace verts H i '' referenceTriangleInteriorᶜ) = 0 := by
    apply nonpos_iff_eq_zero.mp
    simpa only [reference_triangle_boundary_area_zero,mul_zero] using hArea i
  apply measure_mono_null _ (measure_iUnion_null hNull)
  intro x hx
  have hCov := realized_triangle_faces_cover verts H
  obtain ⟨i,p,hp⟩ := mem_iUnion.mp (hCov.symm ▸ (mem_univ x))
  refine mem_iUnion.mpr ⟨i,p,fun h => hx ?_,hp⟩
  exact ⟨i,p,h,hp⟩

end WP.V5.Spectral.PlanarCutoffs
