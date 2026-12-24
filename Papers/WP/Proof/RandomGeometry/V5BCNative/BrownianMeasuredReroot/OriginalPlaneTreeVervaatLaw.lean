import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVervaat

/-! The odd bridge with independent edge marks produces exactly the
uniform ordered marked input, independently of its Vervaat location. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge

open scoped ENNReal

private instance nonemptyShape (m : ℕ) : Nonempty (PlaneShape m) :=
  ⟨(uniformPlaneLabelledTree m).support_nonempty.choose.1⟩

instance finiteBridge (m : ℕ) : Fintype (OddBridge m) :=
  Fintype.ofEquiv _ (vervaat m).symm

instance nonemptyBridge (m : ℕ) : Nonempty (OddBridge m) :=
  ⟨(vervaat m).symm (Classical.choice (nonemptyShape m), 0)⟩

def uniform (m : ℕ) : PMF (OddBridge m) := PMF.uniformOfFintype _

private theorem uniform_push {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : A ≃ B) : (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype B := by
  classical
  ext x
  rw [PMF.map_apply, tsum_eq_single (e.symm x)]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  · intro i hi
    exact ite_eq_right (fun h => hi (e.eq_symm_apply.mpr h.symm))

private theorem uniform_fst {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    (PMF.uniformOfFintype (A × B)).map Prod.fst = PMF.uniformOfFintype A := by
  classical
  ext q
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type_right]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [ENNReal.mul_inv (by simp) (by simp), mul_left_comm,
    ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

/-- The Dyck shape and the actual first minimum index are jointly uniform. -/
theorem uniform_vervaat (m : ℕ) :
    (uniform m).map (vervaat m) = PMF.uniformOfFintype (PlaneShape m × Fin (2 * m + 1)) :=
  uniform_push _

theorem uniform_shape (m : ℕ) :
    (uniform m).map (fun w => (vervaat m w).1) = PMF.uniformOfFintype (PlaneShape m) := by
  change (uniform m).map (Prod.fst ∘ vervaat m) = _
  rw [← PMF.map_comp, uniform_vervaat, uniform_fst]

/-- The number of odd bridges counts every rotation of the ordered input. -/
theorem card (m : ℕ) :
    Fintype.card (OddBridge m) = catalan m * (2 * m + 1) := by
  rw [Fintype.card_congr (vervaat m), Fintype.card_prod, Fintype.card_fin,
    DyckWord.card_dyckWord_semilength_eq_catalan]

abbrev Marked (m : ℕ) := OddBridge m × (Fin m → Fin 3)

def uniformMarked (m : ℕ) : PMF (Marked m) := PMF.uniformOfFintype _

/-- The independent uniform increments decorate the ordered recovered shape. -/
def markedVervaat (m : ℕ) : Marked m ≃ PlaneLabelledTree m × Fin (2 * m + 1) where
  toFun x := (((vervaat m x.1).1, x.2), (vervaat m x.1).2)
  invFun x := ((vervaat m).symm (x.1.1, x.2), x.1.2)
  left_inv x := by simp
  right_inv x := by simp

theorem uniformMarked_apply {m : ℕ} (w : OddBridge m) (f : Fin m → Fin 3) :
    uniformMarked m (w, f) = uniform m w * PMF.uniformOfFintype (Fin m → Fin 3) f := by
  simp only [uniformMarked, uniform, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  exact ENNReal.mul_inv (by simp) (by simp)

/-- Retaining the original rank of the minimum gives a uniform extra mark
independent of the entire ordered marked tree. -/
theorem uniformMarked_vervaat {m : ℕ} (q : PlaneLabelledTree m) (j : Fin (2 * m + 1)) :
    (uniformMarked m).map (markedVervaat m) (q, j) =
      uniformPlaneLabelledTree m q * PMF.uniformOfFintype (Fin (2 * m + 1)) j := by
  rw [uniformMarked, uniform_push]
  simp only [uniformPlaneLabelledTree, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  exact ENNReal.mul_inv (by simp) (by simp)

/-- The original positive-size sample used for the head and scalar laws is
the literal image of the odd bridge with independent spatial increments. -/
theorem uniformMarked_tree (m : ℕ) :
    (uniformMarked m).map (fun x => ((vervaat m x.1).1, x.2)) =
      uniformPlaneLabelledTree m := by
  change (uniformMarked m).map (Prod.fst ∘ markedVervaat m) = _
  rw [← PMF.map_comp, uniformMarked, uniform_push, uniform_fst]
  rfl

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
