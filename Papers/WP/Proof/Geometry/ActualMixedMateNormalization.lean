import Papers.WP.Proof.Geometry.ActualFiniteCutPrescribedGluing

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric unitInterval _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

variable (Γ : Subgroup SL(2, ℝ)) (o : ℍ)
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hc : klein o ∈ interior (affineRegion f)) (hcompact : IsCompact (affineRegion f))

include hcompact in
/-- A whole genuine contact matrix determines its unique original cyclic side. -/
theorem trueSeam_matrix_injective :
    Function.Injective (fun s : trueCyclicSeamLabels Γ o f hc => s.val.2) := by
  intro s t he
  change s.val.2 = t.val.2 at he
  have hi : s.val.1 = t.val.1 := by
    by_contra hij
    let a := orderedAffineVertex f (klein o) hc s.val.1
    let b := orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card s.val.1)
    let w := AffineMap.lineMap a b (1 / 2 : ℝ)
    have hw : w ∈ openSegment ℝ a b := lineMap_mem_openSegment _ _ _ (by norm_num)
    have ht : w ∈ segment ℝ
        (orderedAffineVertex f (klein o) hc t.val.1)
        (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card t.val.1)) := by
      rw [← t.property.2, ← he, s.property.2]
      exact openSegment_subset_segment ℝ _ _ hw
    exact mixed_open_cyclic_side_avoids_other_side f (klein o) hc hcompact
      s.val.1 t.val.1 hij w hw ht
  exact Subtype.ext (Prod.ext hi he)

variable (hm : ∀ s : trueCyclicSeamLabels Γ o f hc,
  ∃ j : Fin (affineVertices f).card,
    closedRelativeDeckContact Γ o f s.val.2⁻¹ = segment ℝ
      (orderedAffineVertex f (klein o) hc j)
      (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card j)))

/-- The original inverse matrix on its proved actual mate, not a separately chosen pairing. -/
def trueSeamMate (s : trueCyclicSeamLabels Γ o f hc) : trueCyclicSeamLabels Γ o f hc :=
  ⟨⟨(hm s).choose, s.val.2⁻¹⟩, inv_ne_one.mpr s.property.1, (hm s).choose_spec⟩

@[simp] theorem trueSeamMate_matrix (s : trueCyclicSeamLabels Γ o f hc) :
    (trueSeamMate Γ o f hc hm s).val.2 = s.val.2⁻¹ := rfl

include hcompact in
/-- Every inverse-contact mate witness is the same actual mate selected by the involution. -/
theorem trueSeamMate_index_of_contact (s : trueCyclicSeamLabels Γ o f hc)
    (j : Fin (affineVertices f).card)
    (hj : closedRelativeDeckContact Γ o f s.val.2⁻¹ = segment ℝ
      (orderedAffineVertex f (klein o) hc j)
      (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card j))) :
    j = (trueSeamMate Γ o f hc hm s).val.1 := by
  let t : trueCyclicSeamLabels Γ o f hc :=
    ⟨⟨j, s.val.2⁻¹⟩, inv_ne_one.mpr s.property.1, hj⟩
  have he : t = trueSeamMate Γ o f hc hm s :=
    trueSeam_matrix_injective Γ o f hc hcompact rfl
  exact congrArg (fun x : trueCyclicSeamLabels Γ o f hc => x.val.1) he

include hcompact in
theorem trueSeamMate_involutive : Function.Involutive (trueSeamMate Γ o f hc hm) := by
  intro s
  apply trueSeam_matrix_injective Γ o f hc hcompact
  simp only [trueSeamMate_matrix, inv_inv]

/-- The full actual finite seam directory with its original inverse involution. -/
def trueSeamMateEquiv : Equiv.Perm (trueCyclicSeamLabels Γ o f hc) where
  toFun := trueSeamMate Γ o f hc hm
  invFun := trueSeamMate Γ o f hc hm
  left_inv := trueSeamMate_involutive Γ o f hc hcompact hm
  right_inv := trueSeamMate_involutive Γ o f hc hcompact hm

variable [IsCancelSMul Γ ℍ]

theorem trueSeamMate_ne_self (s : trueCyclicSeamLabels Γ o f hc) :
    trueSeamMate Γ o f hc hm s ≠ s := by
  intro he
  have hm' : s.val.2 = s.val.2⁻¹ := (congrArg (fun x => x.val.2) he).symm
  exact s.property.1 (actual_self_inverse_eq_one Γ s.val.2 hm')

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Geometry.HyperbolicGaussBonnet

/-- Exact interpolation of two actual trimmed points in the original chord coordinate. -/
theorem lineMap_trimmed (a b : ℂ) (s t u : ℝ) :
    AffineMap.lineMap (AffineMap.lineMap a b s) (AffineMap.lineMap a b t) u =
      AffineMap.lineMap a b (s + (t - s) * u) := by
  simp only [AffineMap.lineMap_apply_module]
  module

/-- A genuine interval homeomorphism that reverses order swaps both exact endpoints. -/
theorem interval_strictAnti_endpoints (Ψ : I ≃ₜ I) (hΨ : StrictAnti Ψ) :
    Ψ 0 = 1 ∧ Ψ 1 = 0 := by
  obtain ⟨u, hu⟩ := Ψ.surjective 1
  obtain ⟨v, hv⟩ := Ψ.surjective 0
  constructor
  · apply Subtype.ext
    change (Ψ 0 : ℝ) = 1
    apply le_antisymm (Ψ 0).property.2
    have hh : (Ψ u : ℝ) ≤ (Ψ 0 : ℝ) := hΨ.antitone (show (0 : I) ≤ u from u.property.1)
    have he := congrArg Subtype.val hu
    change (Ψ u : ℝ) = 1 at he
    linarith
  · apply Subtype.ext
    change (Ψ 1 : ℝ) = 0
    apply le_antisymm
    · have hh : (Ψ 1 : ℝ) ≤ (Ψ v : ℝ) :=
        hΨ.antitone (show v ≤ (1 : I) from v.property.2)
      have he := congrArg Subtype.val hv
      change (Ψ v : ℝ) = 0 at he
      linarith
    · exact (Ψ 1).property.1

/-- Strict reversal on the actual retained subintervals follows from the original
positive-denominator projective formula. No affine 1-t map is inserted. -/
theorem trimmed_matrix_transport_strictAnti
    (g : GL (Fin 2) ℝ) (a b c d : ℂ) (hcd : c ≠ d)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hga : kleinAction g a = d) (hgb : kleinAction g b = c)
    (si ti sj tj : ℝ) (hsi : 0 ≤ si) (hiti : si < ti) (hti : ti ≤ 1) (hjtj : sj < tj)
    (Ψ : I ≃ₜ I)
    (he : ∀ u : I,
      kleinAction g (AffineMap.lineMap a b (si + (ti - si) * (u : ℝ))) =
        AffineMap.lineMap c d (sj + (tj - sj) * (Ψ u : ℝ))) :
    StrictAnti Ψ ∧ Ψ 0 = 1 ∧ Ψ 1 = 0 := by
  let α (u : I) : I := ⟨si + (ti - si) * (u : ℝ), by
    constructor <;> nlinarith [u.property.1, u.property.2]⟩
  have hα : StrictMono α := by
    intro u v huv
    change si + (ti - si) * (u : ℝ) < si + (ti - si) * (v : ℝ)
    have huv' : (u : ℝ) < (v : ℝ) := huv
    nlinarith [mul_pos (sub_pos.mpr hiti) (sub_pos.mpr huv')]
  have hh (u : I) :
      reverseChordWeight (kleinActionDenom g a) (kleinActionDenom g b) (α u) =
        sj + (tj - sj) * (Ψ u : ℝ) := by
    apply AffineMap.lineMap_injective ℝ hcd
    have h := kleinAction_reversed_lineMap g a b ha hb (α u)
    rw [hga, hgb] at h
    exact h.symm.trans (he u)
  have hΨ : StrictAnti Ψ := by
    intro u v huv
    have h := reverseChordWeight_strictAnti _ _
      (kleinActionDenom_pos_closed g a ha) (kleinActionDenom_pos_closed g b hb) (hα huv)
    change reverseChordWeight _ _ (α v) < reverseChordWeight _ _ (α u) at h
    rw [hh, hh] at h
    change (Ψ v : ℝ) < (Ψ u : ℝ)
    by_contra hn
    have hvu : (Ψ u : ℝ) ≤ (Ψ v : ℝ) := le_of_not_gt hn
    nlinarith [mul_nonneg (sub_pos.mpr hjtj).le (sub_nonneg.mpr hvu)]
  exact ⟨hΨ, interval_strictAnti_endpoints Ψ hΨ⟩

end WP.Geometry.HyperbolicGaussBonnet
