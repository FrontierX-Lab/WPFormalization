import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedSwitch

/-! A finite cover using the two omitted points and the punctured affine line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked

open ComplexEtale Pieces
variable {i j : Index copies} {x y : Model 1}


def tile (n : ℕ) : Fin 3 → Cutoff system :=
  ![island (n + 7), cap 1 n, cap 2 n]

theorem reaches (n : ℕ) (hx : x ∈ locus) :
    ∃ k, (tile n k).active (label 0) x := by
  rcases le_or_gt ‖x‖ (spanR n) with hr | hr
  · rcases le_or_gt (width n) (dist x 1) with hw | hw
    · exact ⟨0,island_active n hr hw⟩
    rw [dist_comm,dist_eq_norm] at hw
    have h : x 0 ≠ 0 := by
      intro e
      rw [model_norm,Pi.sub_apply,Pi.one_apply,e,sub_zero,norm_one] at hw
      linarith [width_bound n]
    have hy : (1 - x) ∈ locus := by
      change 1 - x 0 ≠ 1
      simpa using h
    obtain ⟨a⟩ := move 2 hx h hy rfl
    exact ⟨2,Cutoff.active_transfer _ a (cap_active 2 n hw.le)⟩
  · rw [model_norm] at hr
    have ht := (spanR_pos n).trans hr
    have hy : x⁻¹ ∈ locus := by
      change (x 0)⁻¹ ≠ 1
      simpa using (show x 0 ≠ 1 from hx)
    have hw : ‖x⁻¹‖ ≤ width n := by
      rw [model_norm,Pi.inv_apply,norm_inv]
      have he := (one_div_le_one_div_of_le (spanR_pos n) hr.le)
      rw [one_div,one_div] at he
      exact he.trans (by unfold width; linarith [inv_pos.mpr (spanR_pos n)])
    obtain ⟨a⟩ := move 1 hx (norm_pos_iff.mp ht) hy rfl
    exact ⟨1,Cutoff.active_transfer _ a (cap_active 1 n hw)⟩

theorem covers (n : ℕ) (i : Index copies) (hx : x ∈ locus) :
    ∃ k, (tile n k).active i x := by
  by_cases e : x = 0
  · subst x
    let a : system.curve i 0 ⟶ system.curve (label (which i)) 0 :=
      isoOfEq (by unfold parameter;rw [which_label])
    suffices ∃ k, (tile n k).active (label (which i)) 0 by
      obtain ⟨k,hk⟩ := this
      exact ⟨k,Cutoff.active_transfer _ a hk⟩
    generalize which i = j
    fin_cases j
    · exact reaches n origin
    · exact ⟨1,cap_active 1 n (by rw [norm_zero];exact (width_pos n).le)⟩
    · exact ⟨2,cap_active 2 n (by rw [norm_zero];exact (width_pos n).le)⟩
  obtain ⟨y,hy,⟨a⟩⟩ := ordinary i hx e
  obtain ⟨k,hk⟩ := reaches n hy
  exact ⟨k,Cutoff.active_transfer _ a hk⟩

def cover (n : ℕ) : FiniteCover system 3 := ⟨tile n,fun i _ h => covers n i h⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
