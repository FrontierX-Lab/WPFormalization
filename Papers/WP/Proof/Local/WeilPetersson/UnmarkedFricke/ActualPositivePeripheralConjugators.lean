import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTotalBorderedMarkingAction
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualAxialPeripheralReduction
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.LocalAxialFrame
import Papers.WP.Proof.Local.CoreMarking.Geometry

/-! For an original positive labelled cuff, its actual conjugacy class gives
a common compact set of corrected conjugators on compact Fricke families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set Topology
open scoped MatrixGroups Pointwise

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open WP.Geometry.HyperbolicModel.Axial

local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))

private theorem compact_total_positive_peripheral_frames
    (i : Fin n) (hi : i ∉ Z) (A : Set (TotalRepresentation P Z)) (hA : IsCompact A) :
    ∃ C : Set PSL2, IsCompact C ∧
      ∀ ρ ∈ A, ∃ c ∈ C, ρ.val.2.hom (P.generator i) =
        c * (D (ρ.val.1.val i) : PSL2) * c⁻¹ := by
  classical
  let v (ρ : TotalRepresentation P Z) := ρ.val.2.hom (P.generator i)
  have hv : Continuous v := (continuous_representation_evaluation R (P.generator i)).comp
    (continuous_snd.comp continuous_subtype_val)
  have hPeriod (ρ : TotalRepresentation P Z) (c : PSL2) (l : ℝ) (hl : 0 < l)
      (he : v ρ = c * (D l : PSL2) * c⁻¹) : l = ρ.val.1.val i := by
    have hL := ρ.property.boundary_length i ((ρ.val.1.property i).2 hi)
    change physicalLength (v ρ) = _ at hL
    rw [he, physicalLength_conjugate] at hL
    have hD : physicalLength (D l : PSL2) = l := by
      change translationLength (D l) = l
      rw [translationLength_diagonal, abs_of_pos hl]
    exact hD.symm.trans hL
  have hLocal (x : A) :
      ∃ (U : Set (TotalRepresentation P Z)) (C : Set PSL2),
        IsOpen U ∧ x.val ∈ U ∧ IsCompact C ∧
        ∀ ρ ∈ U, ∃ c ∈ C, v ρ = c * (D (ρ.val.1.val i) : PSL2) * c⁻¹ := by
    have hAx := x.val.property.boundary_axial i ((x.val.val.1.property i).2 hi)
    obtain ⟨Q, hQ, hFrame⟩ := actual_axial_frame_continuous_locally
      (hv.continuousAt (x := x.val)) hAx
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds (Q x.val)
    have hQK := hQ.tendsto.eventually (show ∀ᶠ p in 𝓝 (Q x.val), p ∈ K from hxK)
    let W := {ρ | Q ρ ∈ K ∧ ∃ l : ℝ, 0 < l ∧ v ρ = q (Q ρ) * q (D l) * (q (Q ρ))⁻¹}
    have hW : W ∈ 𝓝 x.val := hQK.and hFrame
    refine ⟨interior W, q '' K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hW,
      hK.image QuotientGroup.continuous_mk, ?_⟩
    intro ρ hρ
    obtain ⟨hKρ, l, hl, hEq⟩ := interior_subset hρ
    refine ⟨q (Q ρ), mem_image_of_mem q hKρ, ?_⟩
    change v ρ = q (Q ρ) * q (D (ρ.val.1.val i)) * (q (Q ρ))⁻¹
    simpa only [hPeriod ρ (q (Q ρ)) l hl hEq] using hEq
  choose U C hU hx hC hFrame using hLocal
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover U hU
    (fun ρ hρ => mem_iUnion.mpr ⟨⟨ρ, hρ⟩, hx ⟨ρ, hρ⟩⟩)
  refine ⟨⋃ x ∈ s, C x, s.finite_toSet.isCompact_biUnion (fun x _ => hC x), ?_⟩
  intro ρ hρ
  obtain ⟨x, hxs, hxρ⟩ := mem_iUnion₂.mp (hs hρ)
  obtain ⟨c, hc, he⟩ := hFrame x ρ hxρ
  exact ⟨c, mem_iUnion₂.mpr ⟨x, hxs, hc⟩, he⟩

/-- The genuine original positive peripheral label gives exactly the compact
conjugating-frame input of the total marked properness criterion. -/
theorem actual_total_positive_peripheral_compact_conjugators
    (M : GeometricMarkingGroup P) (i : Fin n) (hi : i ∉ Z)
    (A B : Set (TotalRepresentation P Z)) (hA : IsCompact A) (hB : IsCompact B) :
    ∃ C : Set PSL2, IsCompact C ∧
      ∀ ρ ∈ A, ∀ τ ∈ B, ρ.val.1 = τ.val.1 → ∀ (a : M.geometricAut) (c : PSL2),
        (∀ w : Deck R.val, ρ.val.2.hom (a.val w) = c * τ.val.2.hom w * c⁻¹) →
        ∃ d : Deck R.val, ρ.val.2.hom d * c ∈ C := by
  obtain ⟨CA, hCA, hFA⟩ := compact_total_positive_peripheral_frames P Z i hi A hA
  obtain ⟨CB, hCB, hFB⟩ := compact_total_positive_peripheral_frames P Z i hi B hB
  let L (ρ : TotalRepresentation P Z) := ρ.val.1.val i
  have hL : Continuous L := (continuous_apply i).comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  obtain ⟨Lmax, hLmax⟩ := (hA.image hL).bddAbove
  refine ⟨CA * projectiveAxialInterval Lmax * CB⁻¹,
    (hCA.mul (isCompact_projectiveAxialInterval Lmax)).mul hCB.inv, ?_⟩
  intro ρ hρ τ hτ hLengths a c hc
  let p := P.generator i
  obtain ⟨j, hj⟩ := ((M.geometric_mem a.val).mp a.property).1 i
  let u := ρ.val.2.hom j⁻¹ * c
  have hu : ρ.val.2.hom p = u * τ.val.2.hom p * u⁻¹ := by
    have h := hc p
    rw [show a.val p = j * p * j⁻¹ from hj, map_mul, map_mul, map_inv] at h
    calc
      ρ.val.2.hom p =
          (ρ.val.2.hom j)⁻¹ * (ρ.val.2.hom j * ρ.val.2.hom p * (ρ.val.2.hom j)⁻¹) *
            ρ.val.2.hom j := by group
      _ = u * τ.val.2.hom p * u⁻¹ := by rw [h]; simp only [u, map_inv]; group
  obtain ⟨x, hx, hX⟩ := hFA ρ hρ
  obtain ⟨y, hy, hY⟩ := hFB τ hτ
  have hLength : L ρ = L τ := congrArg (fun S : LengthFace n Z => S.val i) hLengths
  change ρ.val.2.hom p = x * q (D (L ρ)) * x⁻¹ at hX
  change τ.val.2.hom p = y * q (D (L τ)) * y⁻¹ at hY
  rw [← hLength] at hY
  let V := q (D (L ρ))
  let f := x⁻¹ * u * y
  have hF : V = f * V * f⁻¹ := by
    calc
      V = x⁻¹ * ρ.val.2.hom p * x := by rw [hX]; change V = x⁻¹ * (x * V * x⁻¹) * x; group
      _ = f * V * f⁻¹ := by rw [hu, hY]; dsimp only [f, V]; group
  have hPos : 0 < L ρ := (ρ.val.1.property i).2 hi
  obtain ⟨m, hm⟩ := projective_axial_frame_reduce_by_period (L ρ) hPos f hF
  obtain ⟨t, ht, hEq⟩ := hm
  have ht' : t ∈ Icc 0 Lmax := ⟨ht.1, ht.2.trans (hLmax (mem_image_of_mem L hρ))⟩
  have he (z : ℤ) : ρ.val.2.hom p ^ z = x * V ^ z * x⁻¹ := by
    have H : ρ.val.2.hom p = MulAut.conj x V := hX
    rw [H, ← map_zpow]
    rfl
  refine ⟨p ^ m * j⁻¹, ?_⟩
  have hProduct : ρ.val.2.hom (p ^ m * j⁻¹) * c =
      x * (V ^ m * f) * y⁻¹ := by
    rw [map_mul, map_zpow, he]
    dsimp only [f, u]
    group
  change q (D t) = V ^ m * f at hEq
  rw [hProduct, ← hEq]
  exact mul_mem_mul (mul_mem_mul hx (mem_image_of_mem (fun t => (D t : PSL2)) ht'))
    (Set.inv_mem_inv.mpr hy)

end WP.V5.Local.BorderedSource
