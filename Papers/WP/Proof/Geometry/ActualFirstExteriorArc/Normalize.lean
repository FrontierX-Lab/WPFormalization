import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.CompactPairs
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Segments

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FirstExteriorArc
open Set Metric WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicDirichlet
open CutNeighborhood
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))

/-- Normalize a genuine boundary endpoint in the fixed actual compact
Dirichlet lift of the SAME original cut. Both component labels move by the
same actual ambient deck element and the exact physical distance is retained. -/
lemma normalize_frontier_pair {k : ℕ} (z : Fin k → ℍ)
    (C D : selectedComponents Δ F z) (hCD : C≠D) (x y : ℍ)
    (hx : x∈frontier (componentClosure Δ F C.val))
    (hy : y∈componentClosure Δ F D.val) (B : ℝ) (hB : dist x y≤B) :
    ∃ p∈localizedPairs Δ F z (dirichletLift Δ UpperHalfPlane.I (cutTrace Δ F)) B,
      dist p.1 p.2=dist x y := by
  let K := dirichletLift Δ UpperHalfPlane.I (cutTrace Δ F)
  have hproj : OrbitSurface.projection Δ x∈cutTrace Δ F :=
    componentClosure_frontier_projects_to_cut Δ F C.val x hx
  obtain ⟨x',hx',he⟩ := (projection_image_dirichletLift Δ UpperHalfPlane.I (cutTrace Δ F)).symm.subset hproj
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Δ x x').mp he.symm
  let C' : selectedComponents Δ F z :=
    ⟨translateComponent Δ F δ C.val,selectedComponents_translate Δ F z C.val C.property δ⟩
  let D' : selectedComponents Δ F z :=
    ⟨translateComponent Δ F δ D.val,selectedComponents_translate Δ F z D.val D.property δ⟩
  have hneq : C'≠D' := by
    intro h
    exact hCD (Subtype.ext (translateComponent_injective Δ F δ (congrArg Subtype.val h)))
  have hxC : x'∈componentClosure Δ F C'.val := by
    rw [show C'.val=translateComponent Δ F δ C.val from rfl,componentClosure_translate]
    exact ⟨x,(componentClosure_closed Δ F C.val).frontier_subset hx,hδ⟩
  have hyD : δ • y∈componentClosure Δ F D'.val := by
    rw [show D'.val=translateComponent Δ F δ D.val from rfl,componentClosure_translate]
    exact ⟨y,hy,rfl⟩
  have hdist : dist x' (δ • y)=dist x y := by
    rw [←hδ]
    exact (isometry_smul ℍ (δ:SL(2,ℝ))).dist_eq x y
  have htube : δ • y∈cthickening B K :=
    mem_cthickening_of_dist_le _ x' B K hx' (by rw [dist_comm,hdist];exact hB)
  exact ⟨(x',δ • y),⟨hx',htube,C',D',hneq,hxC,hyD⟩,hdist⟩

lemma componentClosure_cut_point_frontier (C : ActualCutComponent Δ F) (x : ℍ)
    (hx : x∈componentClosure Δ F C) (hcut : x∈upstairsCut Δ F) :
    x∈frontier (componentClosure Δ F C) := by
  rw [(componentClosure_closed Δ F C).frontier_eq]
  refine ⟨hx,?_⟩
  intro hi
  rw [componentClosure_interior] at hi
  obtain ⟨w,hw,he⟩ := C.property
  rw [he] at hi
  exact cutComponent_subset Δ F w hi hcut

end WP.V5.Stage1.FirstExteriorArc
