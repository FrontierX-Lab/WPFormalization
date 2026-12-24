import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawSideCatalog
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Finite
import Papers.WP.Proof.Spectral.Funnel.IntrinsicConjugate.EquivariantPrimitiveAxis
import Papers.WP.Proof.Local.SupportFibreConjugacy.Components

/-! Naturality of the original ordered cut under a single equivariant
plane isometry. This preserves actual lifted lines and actual chambers. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
open WP.V5.Spectral.IntrinsicConjugateProof

private theorem classLift_range
    (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ]
    (b : PrimitiveAxis (DeckGroup Δ) univ) (c : Classes.Primitive Δ)
    (hc : Classes.classOf Δ b = c) :
    ∃ d : Δ, axisLift Δ c d = range b.axis := by
  let a := Classes.representative Δ c
  have hRel : conjugateOrInverse a.deck b.deck :=
    (Classes.class_eq_iff Δ a b).mp ((Classes.class_representative Δ c).trans hc.symm)
  let g := (deckEquiv Δ).symm a.deck
  let k := (deckEquiv Δ).symm b.deck
  have hgb : b.deck = deckEquiv Δ k := ((deckEquiv Δ).apply_symm_apply b.deck).symm
  have hga : a.deck = deckEquiv Δ g := ((deckEquiv Δ).apply_symm_apply a.deck).symm
  have hg (t : ℝ) : (g : SL(2,ℝ)) • a.axis t = a.axis (t + a.period) := by
    have h := a.translates t
    rw [hga,deckEquiv_apply] at h
    exact h
  have hb (t : ℝ) : (k : SL(2,ℝ)) • b.axis t = b.axis (t + b.period) := by
    have h := b.translates t
    rw [hgb,deckEquiv_apply] at h
    exact h
  have hk := representedAxis_hyperbolic Δ b k hgb
  have hBR := range_axis_eq k hk b.axis b.isometry b.period b.period_pos hb
  obtain ⟨d,hd⟩ := conjugateOrInverse_pullback Δ hRel
  have hCmp (m : SL(2,ℝ)) (a' : ℝ → ℍ) (hI : Isometry a')
      (hT : ∀ t, m • a' t = a' (t + a.period))
      (hM : (k : SL(2,ℝ)) = (d : SL(2,ℝ)) * m * (d : SL(2,ℝ))⁻¹) :
      (fun z : ℍ => d • z) '' range a' = range b.axis := by
    rw [← range_comp]
    apply Eq.trans (range_axis_eq k hk _ ((isometry_smul ℍ (d : SL(2,ℝ))).comp hI)
      a.period a.period_pos ?_) hBR.symm
    intro t
    change (k : SL(2,ℝ)) • ((d : SL(2,ℝ)) • a' t) =
      (d : SL(2,ℝ)) • a' (t + a.period)
    rw [hM,mul_smul,mul_smul,inv_smul_smul,hT]
  refine ⟨d,?_⟩
  change (fun z : ℍ => d • z) '' range a.axis = range b.axis
  rcases hd with hd | hd
  · exact hCmp g a.axis a.isometry hg (congrArg Subtype.val hd)
  · have hI : Isometry (fun t : ℝ => a.axis (-t)) := a.isometry.comp
      (Isometry.of_dist_eq (fun s t => by simp only [dist_neg_neg]))
    simpa only [WP.Geometry.HyperbolicModel.Axial.Uniqueness.Quotient.range_reverse] using
      hCmp ((g : SL(2,ℝ))⁻¹) (fun t => a.axis (-t)) hI
        (inverse_axis_translates g a.axis a.period hg) (congrArg Subtype.val hd)


section Transport

variable (Γ Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [IsCancelSMul Δ ℍ]
  [DiscreteTopology Δ]
  (E : Γ ≃* Δ) (f : ℍ ≃ᵢ ℍ)
  (hE : ∀ (a : Γ) (z : ℍ), E a • f z = f (a • z))
  (Q : OrbitSurface Γ ≃ₜ OrbitSurface Δ)
  (hQ : ∀ z : ℍ, Q (OrbitSurface.projection Γ z) = OrbitSurface.projection Δ (f z))
  {r : ℕ} (κ : Fin r → Classes.Primitive Γ) (ξ : Fin r → Classes.Primitive Δ)
  (hTrace : ∀ i, Classes.trace Δ (ξ i) = Q '' Classes.trace Γ (κ i))

include hE hQ hTrace in
/-- A single ordered lift is carried to a lift of the same ordered target
curve, including its whole axis and its actual primitive class. -/
theorem image_ordered_axisLift (i : Fin r) (d : Γ) :
    ∃ e : Δ, f '' axisLift Γ (κ i) d = axisLift Δ (ξ i) e := by
  let a := Classes.representative Γ (κ i)
  let B := (deckEquiv Γ).symm.trans (E.trans (deckEquiv Δ))
  have hAct (b : DeckGroup Γ) (z : ℍ) : (B b).val (f z) = f (b.val z) := by
    obtain ⟨g, rfl⟩ := (deckEquiv Γ).surjective b
    simpa only [B, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, deckEquiv_apply, Subgroup.smul_def] using hE g z
  let b := transportAxis B f hAct (fun _ _ => mem_univ _) a
  have hClass : Classes.classOf Δ b = ξ i := by
    apply WP.V5.Stage1.FinitePrimitive.primitive_trace_injective Δ
    rw [Classes.trace_classOf, hTrace i, Classes.trace, image_image]
    change OrbitSurface.projection Δ '' range (f ∘ a.axis) = _
    rw [range_comp, image_image]
    exact image_congr fun z _ => (hQ z).symm
  obtain ⟨e, he⟩ := classLift_range Δ b (ξ i) hClass
  refine ⟨E d * e, ?_⟩
  change f '' ((fun z : ℍ => d • z) '' range a.axis) =
    (fun z : ℍ => (E d * e) • z) '' range (Classes.representative Δ (ξ i)).axis
  calc
    _ = (fun z : ℍ => E d • z) '' (f '' range a.axis) := by
      rw [image_image, image_image]
      exact image_congr fun z _ => (hE d z).symm
    _ = (fun z : ℍ => E d • z) '' axisLift Δ (ξ i) e := by
      rw [he]
      exact congrArg (Set.image (fun z : ℍ => E d • z)) (range_comp f a.axis).symm
    _ = _ := by
      rw [axisLift, image_image]
      exact image_congr fun z _ => (mul_smul _ _ _).symm

end Transport

section Components

variable (Γ Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [IsCancelSMul Δ ℍ]
  (f : ℍ ≃ᵢ ℍ) (Q : OrbitSurface Γ ≃ₜ OrbitSurface Δ)
  (hQ : ∀ z : ℍ, Q (OrbitSurface.projection Γ z) = OrbitSurface.projection Δ (f z))
  (F : Finset (Classes.Primitive Γ)) (J : Finset (Classes.Primitive Δ))
  (hOpen : f '' cutOpen Γ F = cutOpen Δ J)

include hOpen in
omit [IsCancelSMul Γ ℍ] [IsCancelSMul Δ ℍ] in
private theorem cutOpen_image_mem (z : ℍ) (hz : z ∈ cutOpen Γ F) :
    f z ∈ cutOpen Δ J := hOpen.subset ⟨z, hz, rfl⟩

/-- The quotient homeomorphism restricts to the simultaneous open cut. -/
def orderedCutComplementHomeomorph : complement Γ F ≃ₜ complement Δ J :=
  Q.subtype (by
    intro p
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ p
    rw [hQ z]
    change z ∈ cutOpen Γ F ↔ f z ∈ cutOpen Δ J
    rw [← hOpen]
    exact f.injective.mem_set_image.symm)

/-- Equivalence of actual cut component labels on the two surfaces. -/
def orderedCutComponentEquiv : Components Γ F ≃ Components Δ J where
  toFun := (orderedCutComplementHomeomorph Γ Δ f Q hQ F J hOpen).continuous.connectedComponentsMap
  invFun := (orderedCutComplementHomeomorph Γ Δ f Q hQ F J hOpen).symm.continuous.connectedComponentsMap
  left_inv v := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe v
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
      Homeomorph.symm_apply_apply]
  right_inv v := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe v
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
      Homeomorph.apply_symm_apply]

theorem orderedCutComponentEquiv_factoryVertex (z : ℍ) (hz : z ∈ cutOpen Γ F) :
    orderedCutComponentEquiv Γ Δ f Q hQ F J hOpen (factoryVertex Γ F z hz) =
      factoryVertex Δ J (f z) (cutOpen_image_mem Γ Δ f F J hOpen z hz) := by
  change (orderedCutComplementHomeomorph Γ Δ f Q hQ F J hOpen).continuous.connectedComponentsMap
    (ConnectedComponents.mk ⟨OrbitSurface.projection Γ z,hz⟩) = _
  rw [Continuous.connectedComponentsMap_mk]
  apply congrArg ConnectedComponents.mk
  exact Subtype.ext (hQ z)

include hOpen in
omit [IsCancelSMul Γ ℍ] [IsCancelSMul Δ ℍ] in
theorem image_cutComponent (z : ℍ) (hz : z ∈ cutOpen Γ F) :
    f '' cutComponent Γ F z = cutComponent Δ J (f z) :=
  (WP.V5.Local.SupportFibreConjugacy.homeomorph_image_connectedComponentIn
    f.toHomeomorph (cutOpen Γ F) z hz).trans
      (congrArg (fun U => connectedComponentIn U (f z)) hOpen)

include hOpen in
theorem image_cutDomain (z : ℍ) (hz : z ∈ cutOpen Γ F) :
    f '' pieceDomain Γ F z = pieceDomain Δ J (f z) :=
  (f.toHomeomorph.image_closure _).trans
    (congrArg closure (image_cutComponent Γ Δ f F J hOpen z hz))

end Components

end WP.V5.Stage1.DisjointCarriers
