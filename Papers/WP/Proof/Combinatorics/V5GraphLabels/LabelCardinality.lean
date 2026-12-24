import Papers.WP.Proof.Combinatorics.V5GraphLabels.GenusSum
import Papers.WP.Proof.RandomGeometry.PlanarLabelBlocks

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.GraphLabels
open WP.External WP.RandomGeometry
open scoped BigOperators

/-- Literal ordered carrier/exterior rows of disjoint original cusp labels;
only within-row permutations are removed, and zero rows are permitted. -/
def CuspAssignments (n : ℕ) {b c : ℕ} (ac : Fin c → ℕ) (m : Fin b → ℕ) :=
  PlanarLabelBlocks n (c+b) (Fin.append ac m)

instance (n : ℕ) {b c : ℕ} (ac : Fin c → ℕ) (m : Fin b → ℕ) : Fintype (CuspAssignments n ac m) :=
  inferInstanceAs (Fintype (PlanarLabelBlocks n (c+b) (Fin.append ac m)))

theorem cusp_assignments_card (n b c : ℕ) (ac : Fin c → ℕ) (m : Fin b → ℕ)
    (hTotal : (∑ i, ac i)+(∑ i, m i)=n) :
    (Fintype.card (CuspAssignments n ac m) : ℝ) =
      (n.factorial : ℝ)/((∏ i, ((ac i).factorial : ℝ))*(∏ i, ((m i).factorial : ℝ))) := by
  have h := planarLabelBlocks_card n (c+b) (Fin.append ac m)
  simp only [Fin.sum_univ_add,Fin.prod_univ_add,Fin.append_left,Fin.append_right,hTotal,
    Nat.descFactorial_self] at h
  have hz : (Fintype.card (CuspAssignments n ac m) : ℝ)*
      ((∏ i, ((ac i).factorial : ℝ))*(∏ i, ((m i).factorial : ℝ)))=(n.factorial : ℝ) := by
    exact_mod_cast h
  exact (eq_div_iff (by positivity)).mpr hz

/-- The source factorial weight is the actual finite cardinality of all
ordered inherited/exterior cusp-label assignments, not a postulated factor. -/
theorem labeled_term_eq_assignment_card (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) {b c : ℕ} (a p m : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (h ac kc : Fin c → ℕ) (R : ∀ i, Fin (kc i) → ℝ)
    (hTotal : (∑ i, ac i)+(∑ i, m i)=n) :
    labeledGraphTerm P G g n a p m L h ac kc R =
      (Fintype.card (CuspAssignments n ac m) : ℝ)*
        carrierVolumeProduct P G h ac kc R*exteriorVolumeProduct P G a p m L/cuspVolume G g n := by
  rw [cusp_assignments_card n b c ac m hTotal,labeledGraphTerm]
  ring

end WP.V5.Stage1.GraphLabels
