import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningOriginalAttachments
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedStarLower

/-! The joint physical attachment Gram is the energy pairing of the
actual two-endpoint centered evaluations on the high-edge components. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace WP.V5.Stage1.PruningAttachment

open WP.External WP.RandomGeometry.PlanarCut
open WP.V5.Stage1.PruningAttachmentDual WP.V5.Stage1.PruningComponentMass
open WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.PruningRetainedStarLower

variable {n r : ℕ} (D : MulticurveCutData n r)
  (U : Fin r → Finset (Fin D.components)) (E : Finset (Fin r))

/-- The polarized high-edge energy on the original cut vertices. -/
def originalAttachmentEnergyPairing (κ : Fin r → ℝ) (x y : Fin D.components → ℝ) : ℝ :=
  ∑ e : {e : Fin r // e ∉ E}, κ e.val * rootedJump D U x e.val * rootedJump D U y e.val

/-- The scaled matrix of the pairwise energies of the simultaneous profiles. -/
def representedAttachmentGramNorm (κ : Fin r → ℝ) (z : Fin E.card → Fin D.components → ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin (Matrix.of (fun i j : Fin E.card =>
    Real.sqrt (κ (selectedEdge E i)) * originalAttachmentEnergyPairing D U E κ (z i) (z j) *
      Real.sqrt (κ (selectedEdge E j))))).toContinuousLinearMap‖

/-- The trace bound on the full energy Gram uses the actual diagonal
    energies of the simultaneous profiles. -/
theorem representedAttachmentGramNorm_le_energy_trace (κ : Fin r → ℝ)
    (z : Fin E.card → Fin D.components → ℝ) (hκ : ∀ e, 0 < κ e) :
    representedAttachmentGramNorm D U E κ z ≤
      ∑ i, κ (selectedEdge E i) * originalAttachmentEnergyPairing D U E κ (z i) (z i) := by
  classical
  let β (i : Fin E.card) (e : {e : Fin r // e ∉ E}) := κ e.val * rootedJump D U (z i) e.val
  have hMat :
      scaledAttachmentGram (fun i => κ (selectedEdge E i)) (fun e => κ e.val) β =
        Matrix.of (fun i j : Fin E.card =>
          Real.sqrt (κ (selectedEdge E i)) * originalAttachmentEnergyPairing D U E κ (z i) (z j) *
            Real.sqrt (κ (selectedEdge E j))) := by
    ext i j
    simp only [scaledAttachmentGram,Matrix.of_apply,originalAttachmentEnergyPairing]
    congr 2
    apply Finset.sum_congr rfl
    intro e _
    dsimp only [β]
    field_simp [(hκ e.val).ne']
  rw [representedAttachmentGramNorm,←hMat]
  have hTrace := scaledAttachmentGram_opNorm_le_trace (fun i => κ (selectedEdge E i))
    (fun e => κ e.val) β (fun i => (hκ (selectedEdge E i)).le) (fun e => hκ e.val)
  rw [scaledAttachmentGram_trace _ _ _ (fun i => (hκ (selectedEdge E i)).le)] at hTrace
  refine hTrace.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold originalAttachmentEnergyPairing
  apply Finset.sum_congr rfl
  intro e _
  dsimp only [β]
  field_simp [(hκ e.val).ne']

variable {I : Type*} [DecidableEq I] (component : Fin D.components → I)

/-- The endpoint-one centered deviation minus the endpoint-zero deviation,
    using the two actual mass means of each retained edge. -/
def originalAttachmentEvaluation (m : Fin D.components → ℝ) (a : Fin D.components → ℂ)
    (i : Fin E.card) : ℂ :=
  let v₁ := D.edgeVertex (selectedEdge E i, 1)
  let v₀ := D.edgeVertex (selectedEdge E i, 0)
  (a v₁ - componentAverage component m a (component v₁)) -
    (a v₀ - componentAverage component m a (component v₀))

/-- A single family of potentials realizes all of the original signed
    attachment coefficients at once. -/
theorem original_attachment_energy_profiles
    (hside : ∀ e, D.IsSide e (U e)) (m : Fin D.components → ℝ)
    (κ : Fin r → ℝ) (hκ : ∀ e, 0 < κ e) :
    let V (v : Fin D.components) := Finset.univ.filter (fun w => component w = component v)
    let v (i : Fin E.card) (s : Fin 2) := D.edgeVertex (selectedEdge E i, s)
    ∃ z : Fin E.card → Fin D.components → ℝ,
      (∀ (i : Fin E.card) (e : {e : Fin r // e ∉ E}),
          κ e.val * rootedJump D U (z i) e.val =
            attachmentCoefficient D U (V (v i 1)) m (v i 1) e.val -
              attachmentCoefficient D U (V (v i 0)) m (v i 0) e.val) ∧
      originalAttachmentGramNorm D U E component m κ = representedAttachmentGramNorm D U E κ z := by
  classical
  intro V v
  let β (i : Fin E.card) (e : {e : Fin r // e ∉ E}) :=
    attachmentCoefficient D U (V (v i 1)) m (v i 1) e.val -
      attachmentCoefficient D U (V (v i 0)) m (v i 0) e.val
  let j (i : Fin E.card) (e : Fin r) := if h : e ∉ E then β i ⟨e,h⟩ / κ e else 0
  let z (i : Fin E.card) := potential D U Finset.univ (j i)
  have hz (i : Fin E.card) (e : {e : Fin r // e ∉ E}) :
      rootedJump D U (z i) e.val = β i e / κ e.val := by
    have he : e.val ∈ D.internalEdges Finset.univ := by simp [MulticurveCutData.internalEdges]
    rw [rootedJump_potential D U Finset.univ hside (j i) e.val he]
    exact dite_eq_left e.property
  have hcancel (i : Fin E.card) (e : {e : Fin r // e ∉ E}) :
      κ e.val * rootedJump D U (z i) e.val = β i e := by
    rw [hz]
    field_simp [(hκ e.val).ne']
  refine ⟨z,hcancel,?_⟩
  have hMat :
      scaledAttachmentGram (fun i => κ (selectedEdge E i)) (fun e => κ e.val) β =
      Matrix.of (fun i j : Fin E.card =>
        Real.sqrt (κ (selectedEdge E i)) * originalAttachmentEnergyPairing D U E κ (z i) (z j) *
          Real.sqrt (κ (selectedEdge E j))) := by
    ext i k
    simp only [scaledAttachmentGram,Matrix.of_apply,originalAttachmentEnergyPairing]
    congr 2
    apply Finset.sum_congr rfl
    intro e _
    rw [hcancel,hz,mul_div_assoc]
  change ‖(Matrix.toEuclideanLin
    (scaledAttachmentGram (fun i => κ (selectedEdge E i)) (fun e => κ e.val) β)).toContinuousLinearMap‖ = _
  rw [representedAttachmentGramNorm,hMat]

/-- The attachment evaluations have simultaneous energy representatives
    on the literal original vertices. Their full pairwise energy matrix,
    including off-diagonal correlations, realizes the norm used in Q.7. -/
theorem original_attachment_gram_has_exact_energy_representers
    (hside : ∀ e, D.IsSide e (U e)) (hconn : D.ConnectedWithin Finset.univ)
    (root : Fin D.components) (hroot : ∀ e, root ∉ U e)
    (hsame : ∀ v w, component v = component w → ∀ e ∈ E, (v ∈ U e ↔ w ∈ U e))
    (m : Fin D.components → ℝ)
    (hm : ∀ v, 0 < ∑ w ∈ Finset.univ.filter (fun w => component w = component v), m w)
    (κ : Fin r → ℝ) (hκ : ∀ e, 0 < κ e) :
    ∃ z : Fin E.card → Fin D.components → ℝ,
      (∀ i (a : Fin D.components → ℂ),
        originalAttachmentEvaluation D E component m a i =
          ∑ e : {e : Fin r // e ∉ E}, ((κ e.val * rootedJump D U (z i) e.val : ℝ) : ℂ) *
            (a (childEnd D U e.val) - a (parentEnd D U e.val))) ∧
      originalAttachmentGramNorm D U E component m κ = representedAttachmentGramNorm D U E κ z := by
  classical
  let v (i : Fin E.card) (s : Fin 2) := D.edgeVertex (selectedEdge E i, s)
  obtain ⟨z,hcancel,hGram⟩ := original_attachment_energy_profiles D U E component hside m κ hκ
  refine ⟨z,?_,hGram⟩
  intro i a
  have h₁ := component_attachment_eq_high_sum D U E component hside hconn root hroot hsame
    m a (v i 1) (hm (v i 1))
  have h₀ := component_attachment_eq_high_sum D U E component hside hconn root hroot hsame
    m a (v i 0) (hm (v i 0))
  dsimp only at h₁ h₀
  change (a (v i 1) - componentAverage component m a (component (v i 1))) -
    (a (v i 0) - componentAverage component m a (component (v i 0))) = _
  rw [h₁,h₀,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [hcancel,←sub_mul,←Complex.ofReal_sub]

end WP.V5.Stage1.PruningAttachment
