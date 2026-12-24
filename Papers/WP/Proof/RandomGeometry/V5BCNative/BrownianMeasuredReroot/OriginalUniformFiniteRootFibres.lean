import Mathlib.Probability.Distributions.Uniform

/-! Uniform sampling on a finite family of equally sized vertex fibers
is invariant under independently resampling the point of the same
underlying object. -/

noncomputable section
set_option autoImplicit false

open scoped ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

universe u v
variable {B : Type u} (Point : B → Type v)
  [∀ b : B, Fintype (Point b)] [∀ b : B, Nonempty (Point b)]

/-- Uniform choice of a point of the fixed original base object. -/
def uniformFibre (b : B) : PMF (Σ b : B, Point b) :=
  (PMF.uniformOfFintype (Point b)).map (Sigma.mk b)

private theorem uniformFibre_apply_same (b : B) (v : Point b) :
    uniformFibre Point b ⟨b,v⟩ = PMF.uniformOfFintype (Point b) v := by
  classical
  rw [uniformFibre,PMF.map_apply,tsum_eq_single v]
  · simp
  · intro w hw
    have hNe : (⟨b,v⟩ : Σ b : B, Point b) ≠ ⟨b,w⟩ := by
      intro h
      apply hw
      exact (eq_of_heq (Sigma.mk.inj h).2).symm
    simp [hNe]

private theorem uniformFibre_apply_other (b a : B) (v : Point a) (h : b ≠ a) :
    uniformFibre Point b ⟨a,v⟩ = 0 := by
  classical
  rw [uniformFibre,PMF.map_apply]
  have hNe (w : Point b) : (⟨a,v⟩ : Σ b : B, Point b) ≠ ⟨b,w⟩ :=
    fun h' => h (congrArg Sigma.fst h').symm
  simp [hNe]

variable [Fintype B] [Nonempty B] [Nonempty (Σ b : B, Point b)]

/-- Each actual finite point has the uniform law on its base object
and then the uniform law in that same object's fiber. -/
theorem uniformSigma_eq_uniformFibreBind (k : ℕ)
    (hCard : ∀ b : B, Fintype.card (Point b) = k) :
    PMF.uniformOfFintype (Σ b : B, Point b) =
      (PMF.uniformOfFintype B).bind (uniformFibre Point) := by
  classical
  ext q
  rcases q with ⟨b,v⟩
  rw [PMF.bind_apply,tsum_eq_single b]
  · rw [uniformFibre_apply_same]
    simp only [PMF.uniformOfFintype_apply,Fintype.card_sigma,hCard,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,Nat.cast_mul]
    exact ENNReal.mul_inv (by simp) (by simp)
  · intro a ha
    rw [uniformFibre_apply_other Point a b v ha,mul_zero]

/-- Resampling uniformly on the vertices of the same underlying
finite object preserves the original uniform pointed law. -/
theorem uniformSigma_repoint (k : ℕ) (hCard : ∀ b : B, Fintype.card (Point b) = k) :
    (PMF.uniformOfFintype (Σ b : B, Point b)).bind
      (fun q => uniformFibre Point q.1) = PMF.uniformOfFintype (Σ b : B, Point b) := by
  rw [uniformSigma_eq_uniformFibreBind Point k hCard,PMF.bind_bind]
  congr 1
  funext b
  rw [show uniformFibre Point b = (PMF.uniformOfFintype (Point b)).map (Sigma.mk b) from rfl,
    PMF.bind_map]
  change (PMF.uniformOfFintype (Point b)).bind (fun _ => uniformFibre Point b) =
    uniformFibre Point b
  exact PMF.bind_const _ _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
