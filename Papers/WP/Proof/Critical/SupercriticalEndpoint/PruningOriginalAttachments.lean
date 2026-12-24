import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningComponentMass
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningComponentEnergy

/-! Retained endpoints evaluated in the original, jointly oriented, high edges. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace WP.V5.Stage1.PruningAttachment

open WP.External WP.RandomGeometry.PlanarCut
open WP.V5.Stage1.PruningAttachmentDual WP.V5.Stage1.PruningComponentMass
open WP.V5.Stage1.NativeRetainedStar

variable {n r : ℕ} (D : MulticurveCutData n r)
  (U : Fin r → Finset (Fin D.components)) (E : Finset (Fin r))
  {H : Type*} [DecidableEq H]
  (component : Fin D.components → H)

/-- The joint Gram norm for the actual cut vertices and the two physical
slots of each selected edge. All high-edge differences have the same
orientation relative to the original genus root. -/
def originalAttachmentGramNorm (m : Fin D.components → ℝ) (κ : Fin r → ℝ) : ℝ :=
  let V := fun v => Finset.univ.filter (fun w => component w = component v)
  let vertex := fun (i : Fin E.card) (s : Fin 2) => D.edgeVertex (selectedEdge E i, s)
  let β := fun (i : Fin E.card) (e : {e : Fin r // e ∉ E}) =>
    attachmentCoefficient D U (V (vertex i 1)) m (vertex i 1) e.val -
      attachmentCoefficient D U (V (vertex i 0)) m (vertex i 0) e.val
  ‖(Matrix.toEuclideanLin (scaledAttachmentGram
    (fun i => κ (selectedEdge E i)) (fun e => κ e.val) β)).toContinuousLinearMap‖

/-- In the common orientation from the genus root, the attachment
coefficients are literally the path indicator minus the component mass
fraction. Summing only over high edges is exact. -/
theorem component_attachment_eq_high_sum
    (hside : ∀ e, D.IsSide e (U e)) (hconn : D.ConnectedWithin Finset.univ)
    (root : Fin D.components) (hroot : ∀ e, root ∉ U e)
    (hsame : ∀ v w, component v = component w → ∀ e ∈ E, (v ∈ U e ↔ w ∈ U e))
    (m : Fin D.components → ℝ) (a : Fin D.components → ℂ) (v : Fin D.components)
    (hm : 0 < ∑ w ∈ Finset.univ.filter (fun w => component w = component v), m w) :
    let V := Finset.univ.filter (fun w => component w = component v)
    a v - componentAverage component m a (component v) =
      ∑ e : {e : Fin r // e ∉ E},
        (attachmentCoefficient D U V m v e.val : ℂ) *
          (a (childEnd D U e.val) - a (parentEnd D U e.val)) := by
  classical
  let V := Finset.univ.filter (fun w => component w = component v)
  have hv : v ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hzero (e : Fin r) (he : e ∈ E) : attachmentCoefficient D U V m v e = 0 := by
    have hsame' (w : Fin D.components) (hw : w ∈ V) : v ∈ U e ↔ w ∈ U e :=
      hsame v w (Finset.mem_filter.mp hw).2.symm e he
    unfold attachmentCoefficient componentDescendantMass
    by_cases h : v ∈ U e
    · have hh : (∑ w ∈ V, if w ∈ U e then m w else 0) = ∑ w ∈ V, m w :=
        Finset.sum_congr rfl fun w hw => ite_eq_left ((hsame' w hw).mp h)
      rw [ite_eq_left h, hh, div_self hm.ne', sub_self]
    · have hh : (∑ w ∈ V, if w ∈ U e then m w else 0) = 0 :=
        Finset.sum_eq_zero fun w hw => ite_eq_right (mt (hsame' w hw).mpr h)
      simp [h, hh]
  have htel (a' : Fin D.components → ℝ) (w : Fin D.components) :
      a' w - a' root = ∑ e : Fin r, if w ∈ U e then rootedJump D U a' e else 0 := by
    simpa only [potential, MulticurveCutData.internalEdges, Finset.mem_univ, and_self,
      Finset.filter_true] using
      value_sub_root_eq_potential D U Finset.univ hside hconn root (Finset.mem_univ _)
        hroot a' w (Finset.mem_univ _)
  have hreduced (a' : Fin D.components → ℝ) :
      centeredAttachment D V m a' v = ∑ e : {e : Fin r // e ∉ E},
        attachmentCoefficient D U V m v e.val * rootedJump D U a' e.val := by
    rw [centeredAttachment_eq_sum_of_telescopes D U V Finset.univ a' m root hm
      (fun w _ => htel a' w) v hv]
    rw [← Finset.sum_subtype (Finset.univ.filter fun e : Fin r => e ∉ E) (by simp)
      (fun e => attachmentCoefficient D U V m v e * rootedJump D U a' e)]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e _ he
    rw [hzero e (by simpa using he), zero_mul]
  dsimp only
  apply Complex.ext
  · simpa only [centeredAttachment, componentAverage, LinearMap.coe_mk, AddHom.coe_mk,
      Complex.sub_re, Complex.re_sum, Complex.div_ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, rootedJump]
      using hreduced (fun w => (a w).re)
  · simpa only [centeredAttachment, componentAverage, LinearMap.coe_mk, AddHom.coe_mk,
      Complex.sub_im, Complex.im_sum, Complex.div_ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, rootedJump]
      using hreduced (fun w => (a w).im)

/-- Q.13 on the original cut incidence, with a common high-edge orientation,
the exact retained/ambient energy comparison, and the paper's Gram factor. -/
theorem original_component_mean_energy_le
    (hside : ∀ e, D.IsSide e (U e)) (hconn : D.ConnectedWithin Finset.univ)
    (root : Fin D.components) (hroot : ∀ e, root ∉ U e)
    (hsame : ∀ v w, component v = component w → ∀ e ∈ E, (v ∈ U e ↔ w ∈ U e))
    (m : Fin D.components → ℝ) (a : Fin D.components → ℂ)
    (hm : ∀ v, 0 < ∑ w ∈ Finset.univ.filter (fun w => component w = component v), m w)
    (κ : Fin r → ℝ) (hκ : ∀ e, 0 < κ e) (p : Fin r × Fin 2 → ℂ)
    (A K T energy : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hT : 0 ≤ T) (hE : 0 ≤ energy)
    (hretained : ∀ e ∈ E, κ e ≤ K)
    (hcollar : (∑ e, κ e * ‖p (e, 0) - p (e, 1)‖ ^ 2) ≤ energy)
    (htrace : (∑ s, ‖p s - a (D.edgeVertex s)‖ ^ 2) ≤ T * energy)
    (htree : (∑ e, κ e * ‖a (D.edgeVertex (e, 1)) - a (D.edgeVertex (e, 0))‖ ^ 2) ≤
      A * energy) :
    let vertex := fun (i : Fin E.card) (s : Fin 2) => D.edgeVertex (selectedEdge E i, s)
    let y := componentAverage component m a
    (∑ i, κ (selectedEdge E i) * ‖y (component (vertex i 0)) - y (component (vertex i 1))‖ ^ 2) ≤
      (1 + Real.sqrt (2 * (K * T)) +
        Real.sqrt (A * originalAttachmentGramNorm D U E component m κ)) ^ 2 * energy := by
  classical
  dsimp only
  let s := selectedEdge E
  let v (i : Fin E.card) (j : Fin 2) := D.edgeVertex (s i, j)
  let j (e : {e : Fin r // e ∉ E}) := a (childEnd D U e.val) - a (parentEnd D U e.val)
  refine component_mean_energy_le (fun i => κ (s i)) (fun e => κ e.val) _ j
    (fun i => p (s i, 0)) (fun i => p (s i, 1)) (fun i => a (v i 0)) (fun i => a (v i 1))
    (fun i => componentAverage component m a (component (v i 0)))
    (fun i => componentAverage component m a (component (v i 1))) A (K * T) energy hA
    (mul_nonneg hK hT) hE (fun i => (hκ (s i)).le) (fun e => hκ e.val) ?_ ?_ ?_ ?_
  · rw [selectedEdge_sum E (fun e => κ e * ‖p (e, 0) - p (e, 1)‖ ^ 2)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      (fun e _ _ => mul_nonneg (hκ e).le (sq_nonneg _))).trans hcollar
  · let t := fun e => ‖p (e, 0) - a (D.edgeVertex (e, 0))‖ ^ 2 +
      ‖p (e, 1) - a (D.edgeVertex (e, 1))‖ ^ 2
    have ht (e : Fin r) : 0 ≤ t e := by positivity
    have htfull : ∑ e, t e ≤ T * energy := by
      simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, t] using htrace
    change ∑ i, κ (s i) * t (s i) ≤ _
    rw [selectedEdge_sum E (fun e => κ e * t e)]
    calc
      _ ≤ ∑ e ∈ E, K * t e := Finset.sum_le_sum
        (fun e he => mul_le_mul_of_nonneg_right (hretained e he) (ht e))
      _ ≤ K * (T * energy) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
            (fun e _ _ => ht e)).trans htfull) hK
      _ = _ := by ring
  · have hdiff (e : Fin r) :
        ‖a (childEnd D U e) - a (parentEnd D U e)‖ =
          ‖a (D.edgeVertex (e, 1)) - a (D.edgeVertex (e, 0))‖ := by
      rcases parent_child_endpoints D U e with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
      · rw [h₀, h₁]
      · rw [h₀, h₁, norm_sub_rev]
    simp only [j, hdiff]
    rw [← Finset.sum_subtype (Finset.univ.filter fun e : Fin r => e ∉ E) (by simp)
      (fun e => κ e * ‖a (D.edgeVertex (e, 1)) - a (D.edgeVertex (e, 0))‖ ^ 2)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun e _ _ => mul_nonneg (hκ e).le (sq_nonneg _))).trans htree
  · intro i
    have h₀ := component_attachment_eq_high_sum D U E component hside hconn root hroot hsame m a
      (v i 0) (hm (v i 0))
    have h₁ := component_attachment_eq_high_sum D U E component hside hconn root hroot hsame m a
      (v i 1) (hm (v i 1))
    dsimp only at h₀ h₁
    rw [show ∀ x y z w : ℂ, (x - y) - (z - w) = (w - z) - (y - x) by intros; ring,
      h₁, h₀, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [← sub_mul, Complex.ofReal_sub]

end WP.V5.Stage1.PruningAttachment
