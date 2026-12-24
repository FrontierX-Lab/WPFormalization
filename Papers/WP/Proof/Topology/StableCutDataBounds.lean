import Papers.WP.Proof.Critical.CutGraphData

noncomputable section
open scoped BigOperators

namespace WP.Combinatorics.StableCutData

open WP.External Finset
variable {g n r : ℕ}

/-- Exactly the three original cut conditions; no geometric orbit is postulated. -/
def Valid (g : ℕ) (D : MulticurveCutData n r) : Prop :=
  (∀ c, WP.Stable (D.genus c) (D.boundaryCount c)) ∧
    D.ConnectedWithin univ ∧ (∑ c, D.genus c) + r + 1 = g + D.components

def Raw (g n r : ℕ) := {D : MulticurveCutData n r // Valid g D}

/-- The imported sum_complexity has no hypothesis Stable g n. -/
theorem components_le (D : MulticurveCutData n r)
    (hs : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (he : (∑ c, D.genus c) + r + 1 = g + D.components) :
    D.components ≤ WP.complexity g n := by
  calc
    D.components = ∑ _c : Fin D.components, 1 := by simp
    _ ≤ ∑ c : Fin D.components, WP.complexity (D.genus c) (D.boundaryCount c) := by
      apply sum_le_sum
      intro c _
      have h := hs c
      unfold WP.Stable WP.complexity at *
      omega
    _ = _ := WP.Critical.CutGraphData.sum_complexity D hs he

theorem genus_le (D : MulticurveCutData n r)
    (hs : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (he : (∑ c, D.genus c) + r + 1 = g + D.components) (c : Fin D.components) :
    D.genus c ≤ g + WP.complexity g n := by
  have hsingle : D.genus c ≤ ∑ i : Fin D.components, D.genus i :=
    single_le_sum (fun i _ => Nat.zero_le _) (mem_univ c)
  have hcomp := components_le D hs he
  omega

theorem components_pos (D : MulticurveCutData n r) (hc : D.ConnectedWithin univ) :
    1 ≤ D.components := by
  obtain ⟨c, _⟩ := hc.1
  have h := c.isLt
  omega

/-- Global stability is derived, rather than assumed to prove the finite bounds. -/
theorem global_stable (D : MulticurveCutData n r) (h : Valid g D) : WP.Stable g n := by
  have hp := components_pos D h.2.1
  have hb := components_le D h.1 h.2.2
  unfold WP.Stable WP.complexity at *
  omega

theorem no_valid_of_not_stable (h : ¬ WP.Stable g n) (D : MulticurveCutData n r) :
    ¬ Valid g D := fun hv => h (global_stable D hv)

theorem unstable_raw_empty (h : ¬ WP.Stable g n) : IsEmpty (Raw g n r) :=
  ⟨fun a => h (global_stable a.val a.property)⟩

end WP.Combinatorics.StableCutData
