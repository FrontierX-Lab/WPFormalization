import Papers.WP.Proof.Geometry.MarkedParabolicPants.MarkedParametricLocalInverse
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! The actual restricted map has an open image and a smooth honest inverse
where its derivative is invertible and it is injective. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Function Topology

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem fderiv_isInvertible_of_local_inverses {f g : E → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (hLeft : (g ∘ f) =ᶠ[𝓝 x] id) (hRight : (f ∘ g) =ᶠ[𝓝 (f x)] id) :
    (fderiv ℝ f x).IsInvertible := by
  have hEq : g (f x) = x := hLeft.eq_of_nhds
  have hi : HasFDerivAt (g ∘ f) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq hLeft
  have hj : HasFDerivAt (f ∘ g) (ContinuousLinearMap.id ℝ E) (f x) :=
    (hasFDerivAt_id (f x)).congr_of_eventuallyEq hRight
  have hF : HasFDerivAt f (fderiv ℝ f x) (g (f x)) := hEq.symm ▸ hf.hasFDerivAt
  exact ContinuousLinearMap.IsInvertible.of_inverse
    ((hF.comp (f x) hg.hasFDerivAt).unique hj)
    ((hg.hasFDerivAt.comp x hf.hasFDerivAt).unique hi)

theorem fderiv_isInvertible_of_transport {f a b : E → E} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b (f x))
    (hf : DifferentiableAt ℝ f x) (hf' : DifferentiableAt ℝ f (a x))
    (hEq : (f ∘ a) =ᶠ[𝓝 x] (b ∘ f))
    (hA : (fderiv ℝ a x).IsInvertible) (hB : (fderiv ℝ b (f x)).IsInvertible)
    (hF : (fderiv ℝ f x).IsInvertible) :
    (fderiv ℝ f (a x)).IsInvertible := by
  have hm := (hf'.hasFDerivAt.comp x ha.hasFDerivAt).unique
    ((hb.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq hEq)
  rcases hA with ⟨A,hA⟩
  apply (ContinuousLinearMap.isInvertible_comp_equiv (e := A)).mp
  rw [hA,hm]
  exact hB.comp hF

theorem isOpen_invertible_derivative_locus {D : Set E} {G : E → E}
    (hD : IsOpen D) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G D) :
    IsOpen (D ∩ {x | (fderiv ℝ G x).IsInvertible}) :=
  (hG.continuousOn_fderiv_of_isOpen hD (by norm_num)).isOpen_inter_preimage hD
    ContinuousLinearMap.isOpen_setOfPred_isInvertible

/-- Actual global inverse on the exact open image of the restricted map.
Its arbitrary values outside that image are excluded from every conclusion. -/
theorem smooth_marked_map_inverse {D : Set E} {G : E → E}
    (hD : IsOpen D) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G D)
    (hInv : ∀ x ∈ D, (fderiv ℝ G x).IsInvertible) (hInj : InjOn G D) :
    IsOpen (G '' D) ∧
    ∃ inv : E → E, ContDiffOn ℝ (⊤ : ℕ∞) inv (G '' D) ∧
      (∀ x ∈ D, inv (G x) = x) ∧ (∀ y ∈ G '' D, inv y ∈ D ∧ G (inv y) = y) := by
  classical
  have hE (x : E) (hx : x ∈ D) :
      ∃ e : OpenPartialHomeomorph E E, (e : E → E) = G ∧ x ∈ e.source ∧
        ContDiffAt ℝ (⊤ : ℕ∞) e.symm (G x) := by
    obtain ⟨A,hA⟩ := hInv x hx
    have hDiff := (hG x hx).contDiffAt (hD.mem_nhds hx)
    have hDg : HasFDerivAt G (A : E →L[ℝ] E) x := by
      rw [hA]
      exact (hDiff.differentiableAt (by norm_num)).hasFDerivAt
    have hN : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by norm_num
    refine ⟨hDiff.toOpenPartialHomeomorph G hDg hN,rfl, hDiff.mem_toOpenPartialHomeomorph_source hDg hN,?_⟩
    exact hDiff.to_localInverse hDg hN
  have hImage : IsOpen (G '' D) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨e,he,hxE,_⟩ := hE x hx
    have hop : IsOpen (e '' (e.source ∩ D)) := e.isOpen_image_of_subset_source (e.open_source.inter hD) inter_subset_left
    have hmem : G x ∈ e '' (e.source ∩ D) := ⟨x,⟨hxE,hx⟩,by rw [he]⟩
    refine Filter.mem_of_superset (hop.mem_nhds hmem) ?_
    rw [he]
    exact image_mono inter_subset_right
  let inv (y : E) := if hy : y ∈ G '' D then Classical.choose hy else 0
  have hTo (y : E) (hy : y ∈ G '' D) : inv y ∈ D ∧ G (inv y) = y := by
    unfold inv
    rw [dite_eq_left hy]
    exact Classical.choose_spec hy
  have hFrom (x : E) (hx : x ∈ D) : inv (G x) = x :=
    hInj (hTo _ (mem_image_of_mem G hx)).1 hx (hTo _ (mem_image_of_mem G hx)).2
  refine ⟨hImage, inv, ?_,hFrom,hTo⟩
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨e,he,hxE,hEcont⟩ := hE x hx
  have hop : IsOpen (e '' (e.source ∩ D)) := e.isOpen_image_of_subset_source (e.open_source.inter hD) inter_subset_left
  have hm : G x ∈ e '' (e.source ∩ D) := ⟨x,⟨hxE,hx⟩,by rw [he]⟩
  have hAgree : inv =ᶠ[𝓝 (G x)] e.symm := by
    filter_upwards [hop.mem_nhds hm] with z hz
    obtain ⟨p,hp,rfl⟩ := hz
    rw [e.left_inv hp.1,he]
    exact hFrom p hp.2
  exact (hEcont.congr_of_eventuallyEq hAgree).contDiffWithinAt

#print axioms smooth_marked_map_inverse

end WP.V5.Stage1.MarkedPantsFamilyProposal
