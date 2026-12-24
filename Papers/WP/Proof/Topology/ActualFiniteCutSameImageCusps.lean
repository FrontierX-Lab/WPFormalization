import Papers.WP.Proof.Topology.ActualFiniteCutOriginalMarkedData

/-! Actual intrinsic cusps are independent of the lift used to root an open cut component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set

namespace WP.Geometry.HyperbolicCusps

private theorem primitiveParabolics_mem_iff {G H : Subgroup SL(2, ℝ)}
    (E : G ≃* H) (htrace : ∀ a : G,
      |Matrix.trace (E a : SL(2, ℝ)).val| = |Matrix.trace (a : SL(2, ℝ)).val|) (a : G) :
    a ∈ primitiveParabolics G ↔ E a ∈ primitiveParabolics H := by
  change (a ≠ 1 ∧ |Matrix.trace (a : SL(2, ℝ)).val| = 2 ∧
      ∀ b : G, ∀ k : ℕ, 2 ≤ k → b ^ k ≠ a) ↔
    (E a ≠ 1 ∧ |Matrix.trace (E a : SL(2, ℝ)).val| = 2 ∧
      ∀ b : H, ∀ k : ℕ, 2 ≤ k → b ^ k ≠ E a)
  rw [htrace, ← map_one E, E.injective.ne_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro ha b k hk hb
    apply ha (E.symm b) k hk
    apply E.injective
    simpa only [map_pow, E.apply_symm_apply] using hb
  · intro ha b k hk hb
    exact ha (E b) k hk (by rw [← map_pow, hb])

/-- A deck equivalence preserving absolute trace preserves the actual
unoriented primitive cusp classes. -/
def parabolicCuspEquivOfAbsTrace {G H : Subgroup SL(2, ℝ)}
    [DiscreteTopology G] [DiscreteTopology H] [IsCancelSMul G ℍ] [IsCancelSMul H ℍ]
    (E : G ≃* H) (htrace : ∀ a : G,
      |Matrix.trace (E a : SL(2, ℝ)).val| = |Matrix.trace (a : SL(2, ℝ)).val|) :
    ParabolicCuspClass G ≃ ParabolicCuspClass H := by
  let e : primitiveParabolics G ≃ primitiveParabolics H :=
    E.toEquiv.subtypeEquiv (primitiveParabolics_mem_iff E htrace)
  refine Quotient.congr e fun a b => ?_
  rw [← Quotient.eq, ← Quotient.eq, parabolicCuspClass_eq_iff, parabolicCuspClass_eq_iff]
  change (∃ c : G, b.val = c * a.val * c⁻¹ ∨ b.val = c * a.val⁻¹ * c⁻¹) ↔
    (∃ c : H, E b.val = c * E a.val * c⁻¹ ∨ E b.val = c * (E a.val)⁻¹ * c⁻¹)
  constructor
  · rintro ⟨c, hc | hc⟩
    · exact ⟨E c, Or.inl (by simpa only [map_mul, map_inv] using congrArg E hc)⟩
    · exact ⟨E c, Or.inr (by simpa only [map_mul, map_inv] using congrArg E hc)⟩
  · rintro ⟨c, hc | hc⟩
    · refine ⟨E.symm c, Or.inl (E.injective ?_)⟩
      simpa only [map_mul, map_inv, E.apply_symm_apply] using hc
    · refine ⟨E.symm c, Or.inr (E.injective ?_)⟩
      simpa only [map_mul, map_inv, E.apply_symm_apply] using hc

/-- Trace-preserving deck equivalences preserve the actual unoriented primitive cusp classes. -/
def parabolicCuspEquivOfTrace {G H : Subgroup SL(2, ℝ)}
    [DiscreteTopology G] [DiscreteTopology H] [IsCancelSMul G ℍ] [IsCancelSMul H ℍ]
    (E : G ≃* H) (htrace : ∀ a : G,
      Matrix.trace (E a : SL(2, ℝ)).val = Matrix.trace (a : SL(2, ℝ)).val) :
    ParabolicCuspClass G ≃ ParabolicCuspClass H :=
  parabolicCuspEquivOfAbsTrace E fun a => congrArg abs (htrace a)

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicModel.FiniteCut.RegionCompletion

open PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F₁ F₂ : Finset (Classes.Primitive Δ)) (z₁ z₂ : ℍ)

/-- Transport the actual cusp classes by the same deck element as the lifted chamber. -/
def componentCuspEquiv (γ : Δ)
    (hU : (fun p : ℍ => γ • p) '' cutComponent Δ F₁ z₁ = cutComponent Δ F₂ z₂) :
    ParabolicCuspClass (pieceGroup Δ F₁ z₁) ≃ ParabolicCuspClass (pieceGroup Δ F₂ z₂) :=
  parabolicCuspEquivOfTrace (componentGroupConjugacy Δ F₁ F₂ z₁ z₂ γ hU)
    (fun a => Axial.trace_conjugate (a : SL(2, ℝ)) (γ : SL(2, ℝ)))

theorem component_cusp_card_of_sameImage (hz₁ : z₁ ∈ cutOpen Δ F₁)
    (hΩ : ambientComponentImage Δ F₁ z₁ = ambientComponentImage Δ F₂ z₂) :
    Nat.card (ParabolicCuspClass (pieceGroup Δ F₁ z₁)) =
      Nat.card (ParabolicCuspClass (pieceGroup Δ F₂ z₂)) := by
  obtain ⟨γ, hγ⟩ := exists_sameImageTransporter Δ F₁ F₂ z₁ z₂ hz₁ hΩ
  exact Nat.card_congr (componentCuspEquiv Δ F₁ F₂ z₁ z₂ γ hγ)

end WP.Geometry.HyperbolicModel.FiniteCut.RegionCompletion

namespace WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

open PrimitiveAxisBridge ConvexDomain RegionCompletion

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The vertex containing a physical root has precisely that root's open chamber image. -/
theorem componentImage_eq_ambient_of_root (F : Finset (Classes.Primitive Δ))
    (v : Components Δ F) (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (hv : ConnectedComponents.mk
      (⟨OrbitSurface.projection Δ z, hz⟩ : complement Δ F) = v) :
    componentImage Δ F v = ambientComponentImage Δ F z := by
  apply ambient_images_eq_of_meet Δ F _ z (lift_mem Δ F v)
  exact ⟨OrbitSurface.projection Δ z, (componentImage_iff Δ F v _).mpr hv,
    z, mem_cutComponent Δ F z hz, rfl⟩

/-- The same physical open component has the same cusp count in the finite cut
and in the geometry rooted at any lift, even when the two cut systems differ. -/
theorem piece_cusps_eq_of_sameImage
    (F G : Finset (Classes.Primitive Δ)) (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (hsF : ∀ c ∈ F, Set.InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hdF : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (hsG : ∀ c ∈ G, Set.InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hdG : ∀ c ∈ G, ∀ d ∈ G, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (v : Components Δ F) (z : ℍ) (hz : z ∈ cutOpen Δ G)
    (hΩ : componentImage Δ F v = ambientComponentImage Δ G z) :
    (piece Δ F hf hsF hdF v).model.cusps =
      (OriginalBD.borderedGeometry Δ G z hz hf hsG hdG).cusps :=
  component_cusp_card_of_sameImage Δ F G (lift Δ F v) z (lift_mem Δ F v) hΩ

end WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge ConvexDomain RegionCompletion GlobalFactory WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The number of original cusp labels on the marked finite-cut vertex equals the
intrinsic cusp count of the rooted geometry when their physical open images agree. -/
theorem cusp_fiber_card_eq_of_sameImage {k n : ℕ}
    (κ : Fin k → Classes.Primitive Δ) (hi : Function.Injective κ)
    (hs : ∀ i, Set.InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
      (Ico 0 (Classes.length Δ (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
    (v : Components Δ (orderedCut Δ κ))
    (G : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ G)
    (hsG : ∀ c ∈ G, Set.InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hdG : ∀ c ∈ G, ∀ d ∈ G, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (hΩ : componentImage Δ (orderedCut Δ κ) v = ambientComponentImage Δ G z) :
    Nat.card {j : Fin n // (cutData Δ κ hi hs hd hf β).cuspVertex j =
      componentEquiv Δ κ hi hs hd hf β v} =
      (OriginalBD.borderedGeometry Δ G z hz hf hsG hdG).cusps := by
  let a := componentEquiv Δ κ hi hs hd hf β v
  calc
    _ = (pieceAt Δ κ hi hs hd hf β a).model.cusps := by
      rw [← Nat.card_congr (cuspEquiv Δ κ hi hs hd hf β a), Nat.card_fin]
    _ = (OriginalBD.borderedGeometry Δ G z hz hf hsG hdG).cusps := by
      have ha : (componentEquiv Δ κ hi hs hd hf β).symm a = v :=
        (componentEquiv Δ κ hi hs hd hf β).symm_apply_apply v
      change (piece Δ (orderedCut Δ κ) hf (orderedCut_simple Δ κ hs)
        (orderedCut_disjoint Δ κ hd) ((componentEquiv Δ κ hi hs hd hf β).symm a)).model.cusps = _
      rw [ha]
      exact piece_cusps_eq_of_sameImage Δ (orderedCut Δ κ) G hf (orderedCut_simple Δ κ hs)
        (orderedCut_disjoint Δ κ hd) hsG hdG v z hz hΩ

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
