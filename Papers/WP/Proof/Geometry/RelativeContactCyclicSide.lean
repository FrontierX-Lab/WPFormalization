import Papers.WP.Proof.Geometry.RelativeClosedDeckContacts

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.CyclicBoundary

/-- ANY genuine nondegenerate original contact is an entire existing true cyclic side,
even when its matrix was not selected in the finite defining family. -/
theorem nontrivial_relative_contact_is_cyclic_side
    (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] (C : Set ℍ) (o : ℍ)
    {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (hcompact : IsCompact (affineRegion f)) (hc : klein o ∈ interior (affineRegion f))
    (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
    (γ : Γ) (hγ : γ ≠ 1) (hn : (closedRelativeDeckContact Γ o f γ).Nontrivial) :
    ∃ i : Fin (affineVertices f).card,
      closedRelativeDeckContact Γ o f γ = segment ℝ (orderedAffineVertex f (klein o) hc i)
        (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card i)) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨w, hw, w', hw', hww'⟩ := hn
  have hle := deck_nonpos_on_true_relative_closure Γ C o f hclosure γ
  have hlin := contact_comparison_effective Γ o γ hγ w hw.2
  let f' : Option ι → ℂ →ᴬ[ℝ] ℝ := fun r => match r with
    | none => kleinComparisonAffine o (γ • o)
    | some i => f i
  have heq : affineRegion f' = affineRegion f := by
    ext z
    constructor
    · intro hz i
      exact hz (some i)
    · intro hz i
      cases i with
      | none => exact hle z hz
      | some i => exact hz i
  have hcontact : affineContact f' none = closedRelativeDeckContact Γ o f γ := by
    ext z
    simp only [affineContact, heq, closedRelativeDeckContact, f', kleinComparisonAffine_apply]
  have hExt : IsExtreme ℝ (affineRegion f) (closedRelativeDeckContact Γ o f γ) := by
    rw [← heq, ← hcontact]
    exact isExtreme_affineContact f' none
  have hcol : Collinear ℝ (closedRelativeDeckContact Γ o f γ) := by
    rw [← hcontact]
    exact collinear_affineContact f' none hlin
  have hcomp : IsCompact (closedRelativeDeckContact Γ o f γ) :=
    hcompact.of_isClosed_subset (isClosed_closedRelativeDeckContact Γ o f γ) (fun _ hz => hz.1)
  obtain ⟨a, b, ha, hb, hseg⟩ := compact_convex_collinear_eq_segment _ hcomp ⟨w, hw⟩
    (convex_closedRelativeDeckContact Γ o f γ) hcol
  have hae := hExt.extremePoints_subset_extremePoints ha
  have hbe := hExt.extremePoints_subset_extremePoints hb
  have hab : a ≠ b := by
    intro he
    have hwS : w ∈ segment ℝ a b := hseg ▸ hw
    have hw'S : w' ∈ segment ℝ a b := hseg ▸ hw'
    rw [he, segment_same] at hwS hw'S
    exact hww' (hwS.trans hw'S.symm)
  let m := midpoint ℝ a b
  have hmOpen : m ∈ openSegment ℝ a b := midpoint_mem_openSegment a b
  have hmC : m ∈ closedRelativeDeckContact Γ o f γ := by
    rw [hseg]
    exact midpoint_mem_segment a b
  have hmfront : m ∈ frontier (affineRegion f) :=
    supporting_zero_mem_frontier _ (kleinComparisonAffine o (γ • o)) hlin hle hmC.1 hmC.2
  rw [true_faces_frontier_cover f hcompact] at hmfront
  have hmN : m ∉ (affineRegion f).extremePoints ℝ :=
    fun he => (openSegment_disjoint_extremes _ hae.1 hbe.1 hab).le_bot ⟨hmOpen, he⟩
  obtain ⟨e, hme⟩ := mem_iUnion.mp (hmfront.resolve_left hmN)
  have haeFace := (face_isExtreme f e).left_mem_of_mem_openSegment hae.1 hbe.1
    (faceOpen_subset f hcompact e hme) hmOpen
  have hbeFace := (face_isExtreme f e).right_mem_of_mem_openSegment hae.1 hbe.1
    (faceOpen_subset f hcompact e hme) hmOpen
  have hend := face_endpoints_spec f hcompact e
  have hA := (mem_extremePoints_iff_forall_segment.mp hae).2 _ hend.2.1.1 _ hend.2.2.1.1
    (hend.2.2.2 ▸ haeFace)
  have hB := (mem_extremePoints_iff_forall_segment.mp hbe).2 _ hend.2.1.1 _ hend.2.2.1.1
    (hend.2.2.2 ▸ hbeFace)
  have he : closedRelativeDeckContact Γ o f γ = e.val := by
    rw [hseg, hend.2.2.2]
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · exact False.elim (hab (hA.symm.trans hB))
    · rw [hA, hB]
    · rw [hA, hB, segment_symm]
    · exact False.elim (hab (hA.symm.trans hB))
  obtain ⟨i, hi⟩ := trueFace_cyclicChord_exists f hcompact (klein o) hc e
  exact ⟨i, he.trans hi⟩

end WP.Geometry.HyperbolicModel.ConvexDomain
