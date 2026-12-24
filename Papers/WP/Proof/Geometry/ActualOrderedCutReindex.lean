import Papers.WP.Proof.Geometry.ActualOrderedCutCuspTransport
import Papers.WP.Proof.External.MulticurveRestrictionGeometry

/-! Reordering an original cut keeps its actual connected regions, even
when its unlabeled two-vertex graph admits a vertex interchange. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open Set PrimitiveAxisBridge GlobalFactory WP.Geometry.HyperbolicCusps WP.External

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
theorem orderedCut_perm {r : ℕ} (f : Fin r → Classes.Primitive Δ) (e : Equiv.Perm (Fin r)) :
    orderedCut Δ (f ∘ e) = orderedCut Δ f := by
  classical
  ext a
  simp only [orderedCut, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i,hi⟩ => ⟨e i,hi⟩, fun ⟨i,hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem native_same_cut_vertex (F : Finset (Classes.Primitive Δ)) (v : Components Δ F) :
    nativeCoarsenVertex Δ F F (Finset.Subset.refl F) v = v := by
  obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe v
  exact nativeCoarsenVertex_of_point Δ F F _ p

private def sameCutVertexEquiv (F E : Finset (Classes.Primitive Δ)) (h : E = F) :
    Components Δ F ≃ Components Δ E := Equiv.ofBijective
      (nativeCoarsenVertex Δ F E h.le) (by
        subst E
        have he : nativeCoarsenVertex Δ F F _ = id := funext (native_same_cut_vertex Δ F)
        rw [he]
        exact Function.bijective_id)

private theorem sameCutVertexEquiv_genus (F E : Finset (Classes.Primitive Δ)) (h : E = F)
    (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (hFS : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hFD : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (hES : ∀ c ∈ E, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hED : ∀ c ∈ E, ∀ d ∈ E, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (v : Components Δ F) :
    (bordered Δ E hf hES hED (sameCutVertexEquiv Δ F E h v)).genus =
      (bordered Δ F hf hFS hFD v).genus := by
  subst E
  change (bordered Δ F hf hES hED (nativeCoarsenVertex Δ F F (Finset.Subset.refl F) v)).genus = _
  rw [native_same_cut_vertex]

variable {n r : ℕ} (f : Fin r → Classes.Primitive Δ) (hi : Function.Injective f)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (f i)).axis)
    (Ico 0 (Classes.length Δ (f i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (f i)) (Classes.trace Δ (f j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
  (e : Equiv.Perm (Fin r))

local notation "D" => cutData Δ f hi hs hd hf β
local notation "φ" => componentEquiv Δ f hi hs hd hf β
local notation "g" => f ∘ e
local notation "gi" => hi.comp e.injective
local notation "gs" => fun i => hs (e i)
local notation "gd" => fun i j hij => hd (e i) (e j) (e.injective.ne hij)
local notation "E" => cutData Δ g gi gs gd hf β
local notation "ψ" => componentEquiv Δ g gi gs gd hf β
local notation "F₀" => orderedCut Δ f
local notation "F₁" => orderedCut Δ g

/-- The same actual open component in the two orderings, with canonical
identification of original cusp labels and original signed cuff sides. -/
def nativeOrderedReindexVertex : Fin (D).components ≃ Fin (E).components :=
  (φ).symm.trans ((sameCutVertexEquiv Δ F₀ F₁ (orderedCut_perm Δ f e)).trans ψ)

local notation "V" => nativeOrderedReindexVertex Δ f hi hs hd hf β e

theorem native_ordered_reindex_vertex_genus (c : Fin (D).components) :
    (E).genus (V c) = (D).genus c := by
  change (bordered Δ F₁ hf _ _ ((ψ).symm
    (ψ (sameCutVertexEquiv Δ F₀ F₁ _ ((φ).symm c))))).genus = _
  rw [Equiv.symm_apply_apply]
  exact sameCutVertexEquiv_genus Δ F₀ F₁ (orderedCut_perm Δ f e) hf _ _ _ _ _

theorem native_ordered_reindex_vertex_cusp (j : Fin n) :
    V ((D).cuspVertex j) = (E).cuspVertex j :=
  native_ordered_cut_cusp_vertex_transport Δ f hi hs hd hf β e.toEmbedding j

theorem native_ordered_reindex_vertex_half_side (i : Fin r) (j : Fin 2) :
    V ((D).edgeVertex (e i,j)) = (E).edgeVertex (i,j) :=
  native_ordered_cut_retained_half_side_transport Δ f hi hs hd hf β e.toEmbedding i j

/-- This relabeling is root-preserving on the original open complement:
any original point off the cuffs belongs to the relabeled image of its old
component. -/
theorem native_ordered_reindex_vertex_of_point (p : complement Δ F₀) :
    V (φ (ConnectedComponents.mk p)) =
      ψ (ConnectedComponents.mk (⟨p.val, (by rw [orderedCut_perm]; exact p.property)⟩ :
        complement Δ F₁)) := by
  change ψ (nativeCoarsenVertex Δ F₀ F₁ (orderedCut_perm Δ f e).le
    ((φ).symm (φ (ConnectedComponents.mk p)))) = _
  rw [Equiv.symm_apply_apply, nativeCoarsenVertex_of_point]

/-- The actual full-reordering gluing is realized with no sign changes, no
mergers, and no lost cusp marks. -/
def nativeOrderedReindexGluing : (D).Gluing e.toEmbedding E where
  vertexMap := V
  vertex_surjective := (V).surjective
  flip := fun _ => false
  cusp_eq j := (native_ordered_reindex_vertex_cusp Δ f hi hs hd hf β e j).symm
  edge_eq i j := (native_ordered_reindex_vertex_half_side Δ f hi hs hd hf β e i j).symm
  deleted_same_vertex i hi := (hi (e.surjective i)).elim
  fiber_connected a b hab := by
    rw [(V).injective hab]
  genus_euler c := by
    classical
    have hsingleton : Finset.univ.filter (fun a => V a = c) = {((V).symm c)} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact (V).eq_symm_apply.symm
    have hdeleted : (Finset.univ.filter (fun i : Fin r => i ∉ Set.range e.toEmbedding ∧
        V ((D).edgeVertex (i,0)) = c)) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h => h.1 (e.surjective i)
    rw [hsingleton, hdeleted, Finset.card_singleton, Finset.sum_singleton, Finset.card_empty,
      Nat.add_zero]
    congr 1
    simpa only [Equiv.apply_symm_apply, Nat.add_zero] using
      native_ordered_reindex_vertex_genus Δ f hi hs hd hf β e ((V).symm c)

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
