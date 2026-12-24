import Papers.WP.Proof.Geometry.MarkedParabolicPants.MarkedTotalMobius
import Papers.WP.Proof.Geometry.MarkedParabolicPants.RelativeMarkedTransportWeights

/-! Derivative invertibility passes from genuine compact representatives to
all their true marked translates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

@[simp] theorem planeExpression_coe (f : ℍ → ℍ) (z : ℍ) :
    planeExpression f z = ↑(f z) := by
  unfold planeExpression
  have h : 0 < (z : ℂ).im := z.im_pos
  rw [dite_eq_left h]

/-- Literal full parameter-and-point expression. -/
def markedTotalPlane (φ : ℝ → ℍ → ℍ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1,planeExpression (φ p.1) p.2)

theorem markedTotalPlane_deriv_translate
    {I : Set ℝ} (hI : IsOpen I) {W : Set ℍ} (hW : IsOpen W)
    (ρ : FreeGroup Bool →* SL(2,ℝ))
    {moving : ℝ → FreeGroup Bool →* SL(2,ℝ)} (hMove : ∀ g, SmoothMatrixEntries I (fun s => moving s g))
    {φ : ℝ → ℍ → ℍ}
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) (markedTotalPlane φ) (I ×ˢ (((↑) : ℍ → ℂ) '' W)))
    (hInv : ∀ g : FreeGroup Bool, ∀ z ∈ W, ρ g • z ∈ W)
    (hEq : ∀ s ∈ I, ∀ g : FreeGroup Bool, ∀ z ∈ W, φ s (ρ g • z) = moving s g • φ s z)
    {s : ℝ} (hs : s ∈ I) {z : ℍ} (hz : z ∈ W) (g : FreeGroup Bool)
    (hD : (fderiv ℝ (markedTotalPlane φ) (s,(z : ℂ))).IsInvertible) :
    (fderiv ℝ (markedTotalPlane φ) (s,((ρ g • z : ℍ) : ℂ))).IsInvertible := by
  let D := I ×ˢ (((↑) : ℍ → ℂ) '' W)
  let F := markedTotalPlane φ
  let M₀ : ℝ → SL(2,ℝ) := fun _ => ρ g
  let M : ℝ → SL(2,ℝ) := fun t => moving t g
  let a := markedTotalMobius M₀
  let b := markedTotalMobius M
  let p : ℝ × ℂ := (s,z)
  let p' : ℝ × ℂ := (s,↑(ρ g • z : ℍ))
  have hp' : a p = p' := by
    change (s,mobiusExpression (ρ g) z) = p'
    rw [mobiusExpression_on_upper]
  have hFp : F p = (s,↑(φ s z)) := by
    change (s,planeExpression (φ s) z) = _
    rw [planeExpression_coe]
  have hDOpen : IsOpen D := hI.prod (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hW)
  have hpD : p ∈ D := ⟨hs,mem_image_of_mem _ hz⟩
  have hapD : a p ∈ D := hp'.symm ▸ ⟨hs,mem_image_of_mem _ (hInv g z hz)⟩
  have hf : DifferentiableAt ℝ F p :=
    ((hφ p hpD).contDiffAt (hDOpen.mem_nhds hpD)).differentiableAt (by norm_num)
  have hf' : DifferentiableAt ℝ F (a p) :=
    ((hφ _ hapD).contDiffAt (hDOpen.mem_nhds hapD)).differentiableAt (by norm_num)
  let D₀ := I ×ˢ {z : ℂ | 0 < z.im}
  have hD₀ : IsOpen D₀ := hI.prod (isOpen_lt continuous_const Complex.continuous_im)
  have hM₀ : SmoothMatrixEntries I M₀ := by
    intro i j
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ℝ => ρ g i j) I
    exact contDiffOn_const
  have hp₀ : p ∈ D₀ := ⟨hs,z.im_pos⟩
  have hFp₀ : F p ∈ D₀ := hFp.symm ▸ ⟨hs,(φ s z).im_pos⟩
  have ha : DifferentiableAt ℝ a p :=
    ((markedTotalMobius_smooth hM₀ p hp₀).contDiffAt (hD₀.mem_nhds hp₀)).differentiableAt (by norm_num)
  have hb : DifferentiableAt ℝ b (F p) :=
    ((markedTotalMobius_smooth (hMove g) _ hFp₀).contDiffAt (hD₀.mem_nhds hFp₀)).differentiableAt (by norm_num)
  have hA := markedTotalMobius_derivative_isInvertible hI hM₀ hp₀.1 hp₀.2
  have hB := markedTotalMobius_derivative_isInvertible hI (hMove g) hFp₀.1 hFp₀.2
  have hRel : (F ∘ a) =ᶠ[𝓝 p] (b ∘ F) := by
    filter_upwards [hDOpen.mem_nhds hpD] with q hq
    obtain ⟨v,hv,he⟩ := hq.2
    have hRep : q = (q.1,(v : ℂ)) := Prod.ext rfl he.symm
    have hE := hEq q.1 hq.1 g v hv
    conv_lhs => rw [hRep]
    conv_rhs => rw [hRep]
    change (q.1,planeExpression (φ q.1) (mobiusExpression (ρ g) v)) =
      (q.1,mobiusExpression (moving q.1 g) (planeExpression (φ q.1) v))
    simp only [mobiusExpression_on_upper,planeExpression_coe]
    exact Prod.ext rfl (congrArg (UpperHalfPlane.coe : ℍ → ℂ) hE)
  change (fderiv ℝ F p').IsInvertible
  rw [← hp']
  exact fderiv_isInvertible_of_transport ha hb hf hf' hRel hA hB hD

#print axioms markedTotalPlane_deriv_translate

end WP.V5.Stage1.MarkedPantsFamilyProposal
