import Papers.WP.Proof.Local.CutTree.NativeDualTree
import Papers.WP.Proof.Local.CutTree.Regions

/-! The actual fine upstairs chambers map to the genuine singleton
dual tree, contracting exactly the walls removed from the cut. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel.FiniteCut (same_strict_sign)

variable (Γ : SurfaceGroup) {m : ℕ} (A : Fin m → PSLAxis Γ) (i : Fin m)

local notation "B" => (fun _ : Fin 1 => A i)
local notation "X" => Vertex Γ A
local notation "Y" => Vertex Γ B

private theorem original_singleton_cutOpen_superset : cutOpen Γ A ⊆ cutOpen Γ B := by
  intro p hp hB
  change projection Γ p ∈ downstairsCut Γ B at hB
  apply hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp hB
  exact mem_iUnion.mpr ⟨i,hj⟩

private def singletonCutInclusion (z : CutPoint Γ A) : CutPoint Γ B :=
  ⟨z.val,original_singleton_cutOpen_superset Γ A i z.property⟩

/-- Map a marked original fine chamber to its genuine containing
chamber after retaining just the chosen physical cuff. -/
def original_singleton_cut_collapse : X → Y :=
  Quotient.map (singletonCutInclusion Γ A i) (by
    intro x y h
    change connectedComponent (singletonCutInclusion Γ A i x) =
      connectedComponent (singletonCutInclusion Γ A i y)
    apply connectedComponent_eq_iff_mem.mpr
    have hf : Continuous (singletonCutInclusion Γ A i) := continuous_subtype_val.subtype_mk _
    exact hf.mapsTo_connectedComponent y (connectedComponent_eq_iff_mem.mp h))

local notation "C" => original_singleton_cut_collapse Γ A i

/-- Every original lifted point in the fine chamber remains in the
specified original singleton chamber. -/
theorem original_singleton_cut_collapse_region (x : X) :
    componentRegion Γ A x ⊆ componentRegion Γ B (C x) := by
  rintro z ⟨hz,hx⟩
  exact ⟨original_singleton_cutOpen_superset Γ A i hz,congrArg C hx⟩

/-- The collapse has the literal original deck action on both sides. -/
theorem original_singleton_cut_collapse_equivariant (d : Deck Γ) (x : X) :
    C (d • x) = d • C x := by
  obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe x
  rfl

private theorem componentRegion_mem_of_mem_closure_at_cutOpen
    {k : ℕ} {F : Fin k → PSLAxis Γ} {c : Vertex Γ F} {p : ℍ}
    (hp : p ∈ cutOpen Γ F) (h : p ∈ closure (componentRegion Γ F c)) :
    p ∈ componentRegion Γ F c := by
  let v : Vertex Γ F := ConnectedComponents.mk ⟨p,hp⟩
  have hv : p ∈ componentRegion Γ F v := ⟨hp,rfl⟩
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff_nhds.mp h (componentRegion Γ F v)
    ((componentRegion_isOpen Γ F v).mem_nhds hv)
  exact (hq.2.symm.trans hq'.2) ▸ hv

/-- An actual removed wall collapses its two incident chambers. An actual
retained wall remains the same lifted wall of the two distinct images. -/
theorem original_singleton_cut_collapse_shared_wall
    (hA : IsSimpleCut Γ A) {x y : X} (hne : x ≠ y) (L : LiftedWall Γ A)
    (hX : L.val ⊆ frontier (componentRegion Γ A x)) (hY : L.val ⊆ frontier (componentRegion Γ A y))
    (j : Fin m) (d : Deck Γ)
    (hL : L.val = (fun z : ℍ => (d : PSL2) • z) '' range (A j).axis) :
    (j ≠ i → C x = C y) ∧ (j = i →
      C x ≠ C y ∧ ∃ W : LiftedWall Γ B, W.val = L.val ∧
        W.val ⊆ frontier (componentRegion Γ B (C x)) ∧
        W.val ⊆ frontier (componentRegion Γ B (C y))) := by
  have hClos (q : X) (hq : L.val ⊆ frontier (componentRegion Γ A q)) :
      L.val ⊆ closure (componentRegion Γ B (C q)) :=
    fun _ hz => closure_mono (original_singleton_cut_collapse_region Γ A i q) (frontier_subset_closure (hq hz))
  constructor
  · intro hji
    let p := (d : PSL2) • (A j).axis 0
    have hp : p ∈ L.val := hL.symm ▸ mem_image_of_mem _ (mem_range_self 0)
    have hp' : p ∈ cutOpen Γ B := by
      intro hp'
      change projection Γ p ∈ downstairsCut Γ B at hp'
      obtain ⟨J,hJ⟩ := mem_iUnion.mp hp'
      have hPi : projection Γ p ∈ pslAxisTrace Γ (A i) := hJ
      have hPj : projection Γ p ∈ pslAxisTrace Γ (A j) :=
        ⟨(A j).axis 0,mem_range_self 0,(projection_smul Γ d _).symm⟩
      exact Set.disjoint_left.mp (hA.2 j i hji) hPj hPi
    have h₁ := componentRegion_mem_of_mem_closure_at_cutOpen Γ hp' (hClos x hX hp)
    have h₂ := componentRegion_mem_of_mem_closure_at_cutOpen Γ hp' (hClos y hY hp)
    exact h₁.2.symm.trans h₂.2
  · intro hji
    subst j
    let W : LiftedWall Γ B := ⟨L.val,0,d,hL⟩
    have hNoOpen (z : ℍ) (hz : z ∈ L.val) : z ∉ cutOpen Γ B := by
      intro h
      change z ∉ projection Γ ⁻¹' downstairsCut Γ B at h
      rw [preimage_downstairsCut_eq_liftedWalls] at h
      exact h (mem_iUnion.mpr ⟨W,hz⟩)
    have hNew (q : X) (hq : L.val ⊆ frontier (componentRegion Γ A q)) :
        L.val ⊆ frontier (componentRegion Γ B (C q)) := by
      intro z hz
      exact ⟨hClos q hq hz,fun h => hNoOpen z hz (interior_subset h).1⟩
    have hNe : C x ≠ C y := by
      intro he
      obtain ⟨p,hp⟩ := componentRegion_nonempty Γ A x
      obtain ⟨q,hq⟩ := componentRegion_nonempty Γ A y
      have hp' := original_singleton_cut_collapse_region Γ A i x hp
      have hq' : q ∈ componentRegion Γ B (C x) :=
        he.symm ▸ original_singleton_cut_collapse_region Γ A i y hq
      have hPre : IsPreconnected (componentRegion Γ B (C x)) := by
        obtain ⟨z,hz⟩ := ConnectedComponents.surjective_coe (C x)
        rw [componentRegion_eq_componentIn Γ B (C x) z hz]
        exact isPreconnected_connectedComponentIn
      have hNoZero (z : ℍ) (hz : z ∈ componentRegion Γ B (C x)) : wallValue Γ A L z ≠ 0 :=
        fun h => hNoOpen z ((wallValue_eq_zero_iff Γ A L z).mp h) hz.1
      apply positiveChamber_ne_of_common_wall Γ A hA L hne hX hY
      obtain hh | hh := same_strict_sign hPre _ (wallValue_continuous Γ A L).continuousOn hNoZero p q hp' hq'
      · exact iff_of_true ⟨p,hp,hh.1⟩ ⟨q,hq,hh.2⟩
      · refine iff_of_false (fun ⟨z,hz,hpos⟩ => hh.1.not_gt ?_)
          (fun ⟨z,hz,hpos⟩ => hh.2.not_gt ?_)
        · exact (same_wall_sign_of_component Γ A L x hz hp).mp hpos
        · exact (same_wall_sign_of_component Γ A L y hz hq).mp hpos
    exact ⟨hNe,W,rfl,hNew x hX,hNew y hY⟩

/-- Every adjacent true fine edge is either collapsed or gives an actual
adjacency of the chosen singleton graph. -/
theorem original_singleton_cut_collapse_edge (hA : IsSimpleCut Γ A) (x y : X)
    (hXY : (dualGraph Γ A).Adj x y) : C x = C y ∨ (dualGraph Γ B).Adj (C x) (C y) := by
  obtain ⟨hne,L,hX,hY⟩ := hXY
  obtain ⟨j,d,hL⟩ := L.property
  have h := original_singleton_cut_collapse_shared_wall Γ A i hA hne L hX hY j d hL
  by_cases hj : j = i
  · obtain ⟨hn,W,_,hW₁,hW₂⟩ := h.2 hj
    exact Or.inr ⟨hn,W,hW₁,hW₂⟩
  · exact Or.inl (h.1 hj)

#print axioms original_singleton_cut_collapse_region
#print axioms original_singleton_cut_collapse_equivariant
#print axioms original_singleton_cut_collapse_shared_wall
#print axioms original_singleton_cut_collapse_edge

end WP.V5.Local.CutTree
