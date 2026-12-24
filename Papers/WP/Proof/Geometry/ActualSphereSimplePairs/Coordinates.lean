import Papers.WP.Proof.Geometry.ActualSphereSimplePairs.Tree
import Papers.WP.Proof.RandomGeometry.CutVolumeTransport

/-! Whole original two-edge sphere-cut coordinates. The middle is selected
by actual incidence, and the two leaves retain their original edge labels. -/
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
namespace WP.V5.SphereSimple
open WP.External WP.RandomGeometry.PlanarCut WP.V5.Stage1.LeadingCut
variable {n : ℕ} (D : MulticurveCutData n 2)
  (hc : D.ConnectedWithin Finset.univ)
  (he : (∑ c, D.genus c)+2+1=0+D.components)

def middle : Fin D.components := (sphere_two_edge_unique_middle D hc he).choose

theorem middle_mem (e : Fin 2) : middle D hc he ∈ edgeEndpoints D e := by
  have h := (sphere_two_edge_unique_middle D hc he).choose_spec.1
  fin_cases e
  · exact h.1
  · exact h.2

def middleSide (e : Fin 2) : Fin 2 :=
  if D.edgeVertex (e,0) = middle D hc he then 0 else 1

theorem middleSide_spec (e : Fin 2) :
    D.edgeVertex (e,middleSide D hc he e)=middle D hc he := by
  have h := middle_mem D hc he e
  simp only [edgeEndpoints,Finset.mem_insert,Finset.mem_singleton] at h
  unfold middleSide
  split_ifs with h0
  · exact h0
  · exact h.resolve_left (Ne.symm h0) |>.symm

def leaf (e : Fin 2) : Fin D.components :=
  D.edgeVertex (e,(middleSide D hc he e).rev)

theorem leaf_ne_middle (e : Fin 2) : leaf D hc he e ≠ middle D hc he := by
  have h := middleSide_spec D hc he e
  have hn := sphere_two_edge_endpoints_ne D hc he e
  unfold leaf
  generalize middleSide D hc he e = s at *
  fin_cases s
  · simpa using hn.symm.trans_eq h
  · simpa using hn.trans_eq h

theorem edgePair_middle_leaf (e : Fin 2) :
    edgePair D e = s(middle D hc he,leaf D hc he e) := by
  have h := middleSide_spec D hc he e
  unfold leaf edgePair
  generalize middleSide D hc he e = s at *
  fin_cases s
  · change s(D.edgeVertex (e,0),D.edgeVertex (e,1)) =
      s(middle D hc he,D.edgeVertex (e,1))
    exact congrArg (fun a => s(a,D.edgeVertex (e,1))) h
  · change s(D.edgeVertex (e,0),D.edgeVertex (e,1)) =
      s(middle D hc he,D.edgeVertex (e,0))
    change D.edgeVertex (e,1) = middle D hc he at h
    rw [h]
    exact Sym2.eq_swap

theorem leaf_injective : Function.Injective (leaf D hc he) := by
  intro a b hab
  apply original_edgePair_injective D hc (sphere_two_edge_genera D hc he).1
  rw [edgePair_middle_leaf,edgePair_middle_leaf,hab]

def starVertex : Fin 3 → Fin D.components :=
  Fin.cases (middle D hc he) (leaf D hc he)

theorem starVertex_injective : Function.Injective (starVertex D hc he) := by
  intro a b hab
  have h0 := leaf_ne_middle D hc he 0
  have h1 := leaf_ne_middle D hc he 1
  have h01 : leaf D hc he 0 ≠ leaf D hc he 1 := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (leaf_injective D hc he h)
  fin_cases a <;> fin_cases b
  all_goals dsimp only [starVertex,Fin.cases_zero,Fin.cases_succ] at hab
  all_goals first | rfl | exact (h0 hab).elim | exact (h0 hab.symm).elim |
    exact (h1 hab).elim | exact (h1 hab.symm).elim |
    exact (h01 hab).elim | exact (h01 hab.symm).elim

def starVertexEquiv : Fin 3 ≃ Fin D.components :=
  Equiv.ofBijective (starVertex D hc he)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨starVertex_injective D hc he,by simp [(sphere_two_edge_genera D hc he).1]⟩)

end WP.V5.SphereSimple
