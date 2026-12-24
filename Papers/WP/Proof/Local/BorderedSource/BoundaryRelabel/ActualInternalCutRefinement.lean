import Papers.WP.Proof.Local.CutNielsen.Scope
import Mathlib.Data.Fin.Tuple.Basic

/-! A primitive internal waist extends the actual original cut by one
last ordered slot, with exact complements on the same ambient plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.CutTree

variable (Γ : SurfaceGroup) {m : ℕ} (A : Fin m → PSLAxis Γ) (b : PSLAxis Γ)

/-- The exact downstairs support is the old support plus the new
actual geodesic trace. -/
theorem original_append_cut_trace :
    downstairsCut Γ (Fin.snoc A b) = downstairsCut Γ A ∪ pslAxisTrace Γ b := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    revert hi
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro h
      exact Or.inr (by simpa only [Fin.snoc_last] using h)
    · intro h
      exact Or.inl (mem_iUnion.mpr ⟨j,by simpa only [Fin.snoc_castSucc] using h⟩)
  · rintro (h | h)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨i.castSucc,by simpa only [Fin.snoc_castSucc] using hi⟩
    · exact mem_iUnion.mpr ⟨Fin.last m,by simpa only [Fin.snoc_last] using h⟩

/-- The original native cut stays simple after the new interior waist,
and all of its previous ordered axes stay literal. -/
theorem original_append_internal_simple_cut
    (hA : IsSimpleCut Γ A)
    (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period))
    (hB : range b.axis ⊆ cutOpen Γ A) :
    IsSimpleCut Γ (Fin.snoc A b) := by
  have hd (i : Fin m) : Disjoint (pslAxisTrace Γ (A i)) (pslAxisTrace Γ b) := by
    apply disjoint_left.mpr
    rintro p hp ⟨z,hz,rfl⟩
    have ht : projection Γ z ∈ downstairsCut Γ A := mem_iUnion.mpr ⟨i,hp⟩
    exact hB hz ht
  constructor
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.snoc_last,Function.comp_def] using hb
    · simpa only [Fin.snoc_castSucc] using hA.1 i
  · intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun u => ?_) i
    · refine Fin.lastCases ?_ (fun v => ?_) j
      · exact fun h => (h rfl).elim
      · intro _
        simpa only [Fin.snoc_last,Fin.snoc_castSucc] using (hd v).symm
    · refine Fin.lastCases ?_ (fun v => ?_) j
      · intro _
        simpa only [Fin.snoc_last,Fin.snoc_castSucc] using hd u
      · intro h
        simpa only [Fin.snoc_castSucc] using hA.2 u v (fun he => h (congrArg Fin.castSucc he))

/-- The new true old chamber refinement is the pointwise intersection
of the two same upstairs complements. -/
theorem original_append_cut_open :
    cutOpen Γ (Fin.snoc A b) = cutOpen Γ A ∩ cutOpen Γ (fun _ : Fin 1 => b) := by
  have h : downstairsCut Γ (fun _ : Fin 1 => b) = pslAxisTrace Γ b := by
    ext p
    exact ⟨fun hx => (mem_iUnion.mp hx).choose_spec,fun hx => mem_iUnion.mpr ⟨0,hx⟩⟩
  simp only [cutOpen,original_append_cut_trace,h,preimage_union,compl_union]

#print axioms original_append_cut_trace
#print axioms original_append_internal_simple_cut
#print axioms original_append_cut_open

end WP.V5.BoundaryRelabelProposal
