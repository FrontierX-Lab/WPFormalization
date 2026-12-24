import Papers.WP.Proof.Geometry.ActualRetainedSideHomeomorph

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Topology unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

namespace WP.Geometry.HyperbolicGaussBonnet

/-- Genuine original closed chord coordinates, from the actual compact interval into
its actual complex segment. The endpoints may be ideal points. -/
def closedChordHomeomorph (a b : ℂ) (hab : a ≠ b) : I ≃ₜ segment ℝ a b := by
  let f : I → ℂ := fun t => AffineMap.lineMap a b (t : ℝ)
  have hc : Continuous f := AffineMap.lineMap_continuous.comp continuous_subtype_val
  have hi : Function.Injective f := fun s t he =>
    Subtype.ext (AffineMap.lineMap_injective ℝ hab he)
  have hr : range f = segment ℝ a b := by
    rw [segment_eq_image_lineMap]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  exact hc.isClosedEmbedding hi |>.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)

/-- The denominator is a TRUE positive affine combination on the entire real interval. -/
theorem weightedChordDenom_pos (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (t : I) :
    0 < (1-(t : ℝ))*A+(t : ℝ)*B := by
  rcases lt_or_eq_of_le t.property.2 with ht | ht
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) hA)
      (mul_nonneg t.property.1 hB.le)
  · rw [ht]
    norm_num
    exact hB

/-- The actual positive projective weight after reversing the two true endpoint images. -/
def reverseChordWeight (A B : ℝ) (t : ℝ) : ℝ :=
  (1-t)*A/((1-t)*A+t*B)

theorem reverseChordWeight_mem (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (t : I) :
    reverseChordWeight A B t ∈ Icc (0 : ℝ) 1 := by
  have hd := weightedChordDenom_pos A B hA hB t
  constructor
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hA.le) hd.le
  · exact (div_le_one hd).mpr (by nlinarith [mul_nonneg t.property.1 hB.le])

theorem reverseChordWeight_strictAnti (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    StrictAnti (fun t : I => reverseChordWeight A B t) := by
  intro s t hst
  have hs := weightedChordDenom_pos A B hA hB s
  have ht := weightedChordDenom_pos A B hA hB t
  apply (div_lt_div_iff₀ ht hs).mpr
  have hp : 0 < A*B*((t : ℝ)-(s : ℝ)) :=
    mul_pos (mul_pos hA hB) (sub_pos.mpr hst)
  have he : ((1-(s : ℝ))*A)*((1-(t : ℝ))*A+(t : ℝ)*B)-
      ((1-(t : ℝ))*A)*((1-(s : ℝ))*A+(s : ℝ)*B) = A*B*((t : ℝ)-(s : ℝ)) := by ring
  linarith

/-- Exact real rational chord formula, including ideal endpoints. This is not an
unsupported affine equivariance assertion about the actual SL action. -/
theorem kleinAction_reversed_lineMap (g : GL (Fin 2) ℝ) (a b : ℂ)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (t : I) :
    kleinAction g (AffineMap.lineMap a b (t : ℝ)) =
      AffineMap.lineMap (kleinAction g b) (kleinAction g a)
        (reverseChordWeight (kleinActionDenom g a) (kleinActionDenom g b) t) := by
  have hA := kleinActionDenom_pos_closed g a ha
  have hB := kleinActionDenom_pos_closed g b hb
  have hd := weightedChordDenom_pos _ _ hA hB t
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  change fractionalAffine (kleinActionNumer g) (kleinActionDenom g) _ = _
  rw [fractionalAffine_combo (kleinActionNumer g) (kleinActionDenom g)
    (kleinActionNumer_combo g) (kleinActionDenom_combo g) a b (1-(t : ℝ)) (t : ℝ)
      (by ring) hA.ne' hB.ne']
  have he : 1-reverseChordWeight (kleinActionDenom g a) (kleinActionDenom g b) t =
      (t : ℝ)*kleinActionDenom g b /
        ((1-(t : ℝ))*kleinActionDenom g a+(t : ℝ)*kleinActionDenom g b) := by
    unfold reverseChordWeight
    field_simp [hd.ne']
    ring
  rw [he]
  exact add_comm _ _

end WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicDirichlet

/-- Unique genuine affine parameter of a retained real point on its ORIGINAL ordered
Klein chord. No finite/ideal endpoint is deleted or replaced by a fictitious H2 point. -/
def actualRetainedSideParameter (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) (z : actualRetainedSide Γ o F hD δ i) : I :=
  (closedChordHomeomorph (orderedDirichletVertex Γ o F hD i)
    (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))
    (orderedDirichletVertex_adjacent_ne Γ hf o F hD i)).symm ⟨klein z.val, z.property.1⟩

/-- Evaluation returns the original Klein point exactly, including retained true cutpoints. -/
theorem lineMap_actualRetainedSideParameter (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) (z : actualRetainedSide Γ o F hD δ i) :
    AffineMap.lineMap (orderedDirichletVertex Γ o F hD i)
      (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))
      (actualRetainedSideParameter Γ hf o F hD δ i z : ℝ) = klein z.val := by
  exact congrArg Subtype.val ((closedChordHomeomorph _ _
    (orderedDirichletVertex_adjacent_ne Γ hf o F hD i)).apply_symm_apply
      ⟨klein z.val, z.property.1⟩)

/-- The parameter is genuinely continuous in the retained side's actual subspace topology. -/
theorem continuous_actualRetainedSideParameter (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) :
    Continuous (actualRetainedSideParameter Γ hf o F hD δ i) :=
  (closedChordHomeomorph _ _
    (orderedDirichletVertex_adjacent_ne Γ hf o F hD i)).symm.continuous.comp
    ((continuous_klein.comp continuous_subtype_val).subtype_mk _)


/-- Distinct original retained points have distinct genuine original chord parameters. -/
theorem actualRetainedSideParameter_injective (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) :
    Function.Injective (actualRetainedSideParameter Γ hf o F hD δ i) := by
  intro z w he
  apply Subtype.ext
  apply klein_injective
  rw [← lineMap_actualRetainedSideParameter Γ hf o F hD δ i z,
    ← lineMap_actualRetainedSideParameter Γ hf o F hD δ i w, he]

/-- Exact true parameter under the original retained-side pairing: a positive-denominator
fractional expression, not an asserted affine reversal t↦1-t. -/
theorem actualRetainedSidePairing_parameter (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) (z : actualRetainedSide Γ o F hD δ i) :
    (actualRetainedSideParameter Γ hf o F hD δ (actualEdgePairing Γ hf o F hD i)
      (actualRetainedSidePairingHomeomorph Γ hf o F hD δ i z) : ℝ) =
      reverseChordWeight
        (kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ
          (((actualEdgeLabel Γ hf o F hD i)⁻¹ : Γ) : SL(2, ℝ)))
            (orderedDirichletVertex Γ o F hD i))
        (kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ
          (((actualEdgeLabel Γ hf o F hD i)⁻¹ : Γ) : SL(2, ℝ)))
            (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)))
        (actualRetainedSideParameter Γ hf o F hD δ i z : ℝ) := by
  let p := orderedDirichletVertex Γ o F hD
  let next := finRotate (dirichletVertices Γ o F).card
  let j := actualEdgePairing Γ hf o F hD i
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (((actualEdgeLabel Γ hf o F hD i)⁻¹ : Γ) : SL(2, ℝ))
  have hn (k) : ‖p k‖ ≤ 1 := dirichletVertices_norm_le_one Γ hf o F hD _
    (dirichletVertexEnumeration Γ o F hD k).2
  apply AffineMap.lineMap_injective ℝ (orderedDirichletVertex_adjacent_ne Γ hf o F hD j)
  rw [lineMap_actualRetainedSideParameter]
  have hh := kleinAction_reversed_lineMap g (p i) (p (next i)) (hn i) (hn (next i))
    (actualRetainedSideParameter Γ hf o F hD δ i z)
  rw [lineMap_actualRetainedSideParameter] at hh
  have he := actualEdgePairing_endpoints_reverse Γ hf o F hD i
  change kleinAction g (p i) = p (next j) ∧ kleinAction g (p (next i)) = p j at he
  rw [he.1, he.2, kleinAction_klein] at hh
  exact hh

/-- The true same-δ homeomorphism reverses the original ordered chord parameters
strictly, for every retained point pair. Closing edges and ideal endpoints remain. -/
theorem actualRetainedSidePairing_order_reverse (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) (z w : actualRetainedSide Γ o F hD δ i) :
    actualRetainedSideParameter Γ hf o F hD δ (actualEdgePairing Γ hf o F hD i)
        (actualRetainedSidePairingHomeomorph Γ hf o F hD δ i z) <
      actualRetainedSideParameter Γ hf o F hD δ (actualEdgePairing Γ hf o F hD i)
        (actualRetainedSidePairingHomeomorph Γ hf o F hD δ i w) ↔
      actualRetainedSideParameter Γ hf o F hD δ i w <
        actualRetainedSideParameter Γ hf o F hD δ i z := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (((actualEdgeLabel Γ hf o F hD i)⁻¹ : Γ) : SL(2, ℝ))
  have hn (k) : ‖orderedDirichletVertex Γ o F hD k‖ ≤ 1 :=
    dirichletVertices_norm_le_one Γ hf o F hD _ (dirichletVertexEnumeration Γ o F hD k).2
  have hs := reverseChordWeight_strictAnti _ _
    (kleinActionDenom_pos_closed g _ (hn i))
    (kleinActionDenom_pos_closed g _ (hn (finRotate (dirichletVertices Γ o F).card i)))
  change ((actualRetainedSideParameter Γ hf o F hD δ _
    (actualRetainedSidePairingHomeomorph Γ hf o F hD δ i z) : I) : ℝ) <
    ((actualRetainedSideParameter Γ hf o F hD δ _
      (actualRetainedSidePairingHomeomorph Γ hf o F hD δ i w) : I) : ℝ) ↔ _
  rw [actualRetainedSidePairing_parameter, actualRetainedSidePairing_parameter]
  constructor
  · intro h
    by_contra hnlt
    have hle := hs.antitone (le_of_not_gt hnlt)
    exact (not_le_of_gt h) hle
  · intro h
    exact hs h

end WP.Geometry.HyperbolicDirichlet
