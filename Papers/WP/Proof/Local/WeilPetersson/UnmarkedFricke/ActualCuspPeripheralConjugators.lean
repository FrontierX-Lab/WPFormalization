import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTotalBorderedMarkingAction
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.LocalParabolicUnitFrame
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualParabolicPeripheralReduction

/-! A labelled cusp yields compact conjugating frames in every original
marked holonomy family that contains that fixed cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set Topology
open scoped MatrixGroups Pointwise

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))

private theorem compact_total_cusp_peripheral_frames
    (i : Fin n) (hi : i ∈ Z) (A : Set (TotalRepresentation P Z)) (hA : IsCompact A) :
    ∃ C : Set PSL2, IsCompact C ∧
      ∀ ρ ∈ A, ∃ c ∈ C, ∃ e : ℝ, |e| = 1 ∧
        ρ.val.2.hom (P.generator i) = c * q (unipotent e) * c⁻¹ := by
  classical
  let v (ρ : TotalRepresentation P Z) := ρ.val.2.hom (P.generator i)
  have hv : Continuous v := (continuous_representation_evaluation R (P.generator i)).comp
    (continuous_snd.comp continuous_subtype_val)
  have hPar (ρ : TotalRepresentation P Z) : IsParabolicPSL (v ρ) := by
    refine (ρ.property.cusps (P.generator i)).mpr
      ⟨i, 1, 1, (ρ.val.1.property i).1 hi, by norm_num, ?_⟩
    simp
  have hLocal (x : A) :
      ∃ (U : Set (TotalRepresentation P Z)) (C : Set PSL2),
        IsOpen U ∧ x.val ∈ U ∧ IsCompact C ∧
        ∀ ρ ∈ U, ∃ c ∈ C, ∃ e : ℝ, |e| = 1 ∧ v ρ = c * q (unipotent e) * c⁻¹ := by
    obtain ⟨Q, hQ, hFrame⟩ :=
      actual_parabolic_unit_frame_continuous_locally (hv.continuousAt (x := x.val)) hPar
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds (Q x.val)
    have hQK := hQ.tendsto.eventually (show ∀ᶠ p in 𝓝 (Q x.val), p ∈ K from hxK)
    let W := {ρ | Q ρ ∈ K ∧ ∃ e : ℝ, |e| = 1 ∧
      v ρ = q (Q ρ) * q (unipotent e) * (q (Q ρ))⁻¹}
    have hW : W ∈ 𝓝 x.val := hQK.and hFrame
    refine ⟨interior W, q '' K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hW,
      hK.image QuotientGroup.continuous_mk, ?_⟩
    intro ρ hρ
    obtain ⟨hKρ, e, he, hEq⟩ := interior_subset hρ
    exact ⟨q (Q ρ), mem_image_of_mem q hKρ, e, he, hEq⟩
  choose U C hU hx hC hFrame using hLocal
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover U hU
    (fun ρ hρ => mem_iUnion.mpr ⟨⟨ρ, hρ⟩, hx ⟨ρ, hρ⟩⟩)
  refine ⟨⋃ x ∈ s, C x, s.finite_toSet.isCompact_biUnion (fun x _ => hC x), ?_⟩
  intro ρ hρ
  obtain ⟨x, hxs, hxρ⟩ := mem_iUnion₂.mp (hs hρ)
  obtain ⟨c, hc, e, he, hEq⟩ := hFrame x ρ hxρ
  exact ⟨c, mem_iUnion₂.mpr ⟨x, hxs, hc⟩, e, he, hEq⟩

/-- Every actual face with a specified cusp admits the compact corrected
conjugators required for properness of the original marking action. -/
theorem actual_total_cusp_peripheral_compact_conjugators
    (M : GeometricMarkingGroup P) (i : Fin n) (hi : i ∈ Z)
    (A B : Set (TotalRepresentation P Z)) (hA : IsCompact A) (hB : IsCompact B) :
    ∃ C : Set PSL2, IsCompact C ∧
      ∀ ρ ∈ A, ∀ τ ∈ B, ∀ (a : M.geometricAut) (c : PSL2),
        (∀ w : Deck R.val, ρ.val.2.hom (a.val w) = c * τ.val.2.hom w * c⁻¹) →
        ∃ d : Deck R.val, ρ.val.2.hom d * c ∈ C := by
  obtain ⟨CA, hCA, hFA⟩ := compact_total_cusp_peripheral_frames P Z i hi A hA
  obtain ⟨CB, hCB, hFB⟩ := compact_total_cusp_peripheral_frames P Z i hi B hB
  refine ⟨CA * projectiveParabolicInterval * CB⁻¹,
    (hCA.mul isCompact_projectiveParabolicInterval).mul hCB.inv, ?_⟩
  intro ρ hρ τ hτ a c hc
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
  obtain ⟨x, hx, e, he, hX⟩ := hFA ρ hρ
  obtain ⟨y, hy, f, hf, hY⟩ := hFB τ hτ
  let V := q (unipotent e)
  let W := q (unipotent f)
  let k := x⁻¹ * u * y
  have hF : V = k * W * k⁻¹ := by
    calc
      V = x⁻¹ * ρ.val.2.hom p * x := by rw [hX]; change V = x⁻¹ * (x * V * x⁻¹) * x; group
      _ = k * W * k⁻¹ := by rw [hu, hY]; dsimp only [k, W]; group
  obtain ⟨m, hm⟩ := projective_unit_parabolic_frame_reduce_by_period e f he hf k hF
  have hPow (z : ℤ) : ρ.val.2.hom p ^ z = x * V ^ z * x⁻¹ := by
    have H : ρ.val.2.hom p = MulAut.conj x V := hX
    rw [H, ← map_zpow]
    rfl
  refine ⟨p ^ m * j⁻¹, ?_⟩
  have hProduct : ρ.val.2.hom (p ^ m * j⁻¹) * c =
      x * (V ^ m * k) * y⁻¹ := by
    rw [map_mul, map_zpow, hPow]
    dsimp only [k, u]
    group
  rw [hProduct]
  exact mul_mem_mul (mul_mem_mul hx hm) (Set.inv_mem_inv.mpr hy)

end WP.V5.Local.BorderedSource
