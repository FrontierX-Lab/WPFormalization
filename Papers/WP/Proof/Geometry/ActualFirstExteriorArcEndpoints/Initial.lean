import Papers.WP.Proof.Geometry.ActualFirstExteriorArcEndpoints.Whole
import Papers.WP.Proof.Geometry.ActualCutNeighborhood.FiniteFamily

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FirstExteriorArc
open Set Metric WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open CutNeighborhood

/-- The original selected index is retained even when physical lengths repeat. -/
def originalSelectedComponent (Δ : Subgroup SL(2,ℝ)) (F : Finset (Classes.Primitive Δ))
    {k : ℕ} (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen Δ F) (i : Fin k) :
    selectedComponents Δ F z :=
  ⟨⟨cutComponent Δ F (z i),z i,hz i,rfl⟩,i,1,by simp⟩

lemma originalSelectedComponent_closure (Δ : Subgroup SL(2,ℝ)) (F : Finset (Classes.Primitive Δ))
    {k : ℕ} (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen Δ F) (i : Fin k) :
    componentClosure Δ F (originalSelectedComponent Δ F z hz i).val=pieceDomain Δ F (z i) := rfl

lemma closed_core_image_eq_projection (Δ : Subgroup SL(2,ℝ)) (F : Finset (Classes.Primitive Δ))
    (w : ℍ) : ambientMap Δ F w '' coreImage Δ F w=
      OrbitSurface.projection Δ '' pieceDomain Δ F w := by
  rw [coreImage,Set.image_image]
  simp only [ambientMap_project]

lemma transported_original_components_ne (Δ : Subgroup SL(2,ℝ)) (F : Finset (Classes.Primitive Δ))
    {k : ℕ} (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen Δ F)
    (hpair : Pairwise (fun i j => Disjoint
      (ambientMap Δ F (z i) '' coreImage Δ F (z i))
      (ambientMap Δ F (z j) '' coreImage Δ F (z j))))
    (i j : Fin k) (hij : i≠j) (δ : Δ) :
    translateComponent Δ F δ (originalSelectedComponent Δ F z hz i).val≠
      (originalSelectedComponent Δ F z hz j).val := by
  intro he
  have hC : z i∈pieceDomain Δ F (z i) := subset_closure (mem_cutComponent Δ F (z i) (hz i))
  have hδC : δ • z i∈componentClosure Δ F
      (translateComponent Δ F δ (originalSelectedComponent Δ F z hz i).val) := by
    rw [componentClosure_translate,originalSelectedComponent_closure]
    exact ⟨z i,hC,rfl⟩
  rw [he,originalSelectedComponent_closure] at hδC
  have hd : Disjoint (ambientMap Δ F (z i) '' coreImage Δ F (z i))
      (ambientMap Δ F (z j) '' coreImage Δ F (z j)) := hpair hij
  rw [closed_core_image_eq_projection,closed_core_image_eq_projection] at hd
  have hi : OrbitSurface.projection Δ (z i)∈OrbitSurface.projection Δ '' pieceDomain Δ F (z i) :=
    ⟨z i,hC,rfl⟩
  have hj : OrbitSurface.projection Δ (z i)∈OrbitSurface.projection Δ '' pieceDomain Δ F (z j) := by
    have hh : OrbitSurface.projection Δ (δ • z i)∈OrbitSurface.projection Δ '' pieceDomain Δ F (z j) :=
      ⟨δ • z i,hδC,rfl⟩
    simpa only [OrbitSurface.projection_smul] using hh
  exact Set.disjoint_left.mp hd hi hj

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- Actual failure of the original joint intrinsic neighborhoods supplies
a short pair of DISTINCT selected lift cores. No arc or bad event is assumed. -/
theorem short_pair_of_joint_neighborhood_failure (F : Finset (Classes.Primitive Δ))
    {k : ℕ} (z : Fin k → ℍ) (hz : ∀ i,z i∈cutOpen Δ F)
    (hpair : Pairwise (fun i j => Disjoint
      (ambientMap Δ F (z i) '' coreImage Δ F (z i))
      (ambientMap Δ F (z j) '' coreImage Δ F (z j))))
    (R : ℝ) (hfail : ¬Function.Injective
      (jointNeighborhoodProjection Δ (fun _ : Fin k => F) z (fun _ => R))) :
    ∃ C D : selectedComponents Δ F z,C≠D ∧ ∃ x∈componentClosure Δ F C.val,
      ∃ y∈componentClosure Δ F D.val,dist x y<2*R := by
  classical
  by_cases hself : ∀ i,InjOn (ambientMap Δ F (z i)) (coreNeighborhood Δ F (z i) R)
  · have hn : ¬Pairwise (fun i j => Disjoint
        (ambientMap Δ F (z i) '' coreNeighborhood Δ F (z i) R)
        (ambientMap Δ F (z j) '' coreNeighborhood Δ F (z j) R)) := by
      intro hp
      exact hfail ((joint_projection_injective_iff Δ (fun _ => F) z (fun _ => R)).mpr ⟨hself,hp⟩)
    unfold Pairwise at hn
    push Not at hn
    obtain ⟨i,j,hij,hbad⟩ := hn
    obtain ⟨δ,a,ha,b,hb,hd⟩ := intersecting_neighborhood_core_points Δ F (z i) (hz i)
      F (z j) (hz j) R R hbad
    let C : selectedComponents Δ F z :=
      ⟨translateComponent Δ F δ (originalSelectedComponent Δ F z hz i).val,
        selectedComponents_translate Δ F z _ (originalSelectedComponent Δ F z hz i).property δ⟩
    let D := originalSelectedComponent Δ F z hz j
    have hne : C≠D := by
      intro he
      exact transported_original_components_ne Δ F z hz hpair i j hij δ (congrArg Subtype.val he)
    have hxC : δ • a∈componentClosure Δ F C.val := by
      change δ • a∈componentClosure Δ F (translateComponent Δ F δ _)
      rw [componentClosure_translate,originalSelectedComponent_closure]
      exact ⟨a,ha,rfl⟩
    exact ⟨C,D,hne,δ • a,hxC,b,hb,by linarith⟩
  · obtain ⟨i,hi⟩ := not_forall.mp hself
    obtain ⟨δ,hδ,a,ha,b,hb,hd⟩ := noninjective_neighborhood_core_points Δ F (z i) (hz i) R hi
    let D := originalSelectedComponent Δ F z hz i
    let C : selectedComponents Δ F z :=
      ⟨translateComponent Δ F δ D.val,selectedComponents_translate Δ F z D.val D.property δ⟩
    have hne : C≠D := by
      intro he
      have hval := congrArg (fun E : selectedComponents Δ F z => E.val.val) he
      change (fun x : ℍ => δ • x) '' cutComponent Δ F (z i)=cutComponent Δ F (z i) at hval
      exact hδ ((mem_pieceGroup_iff_stabilizes_component Δ F (z i) δ).mpr hval)
    have hxC : δ • a∈componentClosure Δ F C.val := by
      change δ • a∈componentClosure Δ F (translateComponent Δ F δ D.val)
      rw [componentClosure_translate,originalSelectedComponent_closure]
      exact ⟨a,ha,rfl⟩
    exact ⟨C,D,hne,δ • a,hxC,b,hb,hd⟩

end WP.V5.Stage1.FirstExteriorArc
