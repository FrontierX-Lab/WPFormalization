import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingOrderedRecursion

/-! Exact ordered slots of the old labelled boundaries, with repetitions of lengths allowed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
variable {g n r : ℕ} {i : Fin n} {D E : MulticurveCutData n r}

open WP.V5.GenuineChildCut WP.V5.Local.Statements
variable {S : Fixed} {i : Fin S.n} {L : List ℝ}

namespace BoundaryList

variable (B : BoundaryList S i L)

def entries (L : List ℝ) : List (Other L) :=
  List.ofFn fun j : Fin L.length => (⟨j.val,Finset.mem_range.mpr j.isLt⟩ : Other L)

theorem nodup (L : List ℝ) : (entries L).Nodup := by
  apply List.nodup_ofFn_ofInjective
  exact fun _ _ he => Fin.ext (Subtype.mk.inj he)

theorem mem_entries (j : Other L) : j ∈ entries L := by
  rw [entries,List.mem_ofFn']
  exact ⟨⟨j.val,Finset.mem_range.mp j.property⟩,rfl⟩

theorem values (L : List ℝ) :
    (entries L).map Subtype.val = List.range L.length := by
  apply List.ext_getElem
  · simp [entries]
  intro j hj hk
  simp [entries]

theorem data : (entries L).map (fun j => S.L (B.get j).val) = L := by
  apply List.ext_getElem
  · simp [entries]
  intro j hj hk
  rw [List.getElem_map,B.length_eq]
  simp [entries,hk]

theorem erase (j : Other L) :
    (entries L).erase j = (entries L).eraseIdx j.val := by
  have h : j.val < (entries L).length := by
    simpa [entries] using Finset.mem_range.mp j.property
  have he : (entries L)[j.val] = j := by simp [entries]
  exact (congrArg (entries L).erase he.symm).trans ((nodup L).erase_getElem j.val h)

theorem selected (p : ℕ → Bool) :
    ((entries L).filter fun j => p j.val).map (fun j => S.L (B.get j).val) = choose p L := by
  rw [choose,← values L,List.filter_map,List.map_map]
  exact List.map_congr_left fun j _ => B.length_eq j

end BoundaryList
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
