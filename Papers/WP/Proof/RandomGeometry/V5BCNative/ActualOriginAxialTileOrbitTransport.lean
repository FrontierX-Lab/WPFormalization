import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialTilePeriodDomain
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

/-! The period shift of each crossing interval is the exact original
deck translation of its lifted tile. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots (zpow_smul_axis)

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginLiftedFanCell S i

private theorem actual_origin_axial_zpow_moves_tile
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (k : ℤ) (t : Cell) (w : ℝ)
    (h : klein (conjugator _ hγ • axis w) ∈ interior (actualOriginLiftedFanTriangle S i t)) :
    klein (conjugator _ hγ • axis (w + k * translationLength (γ : SL(2, ℝ)))) ∈
      interior (actualOriginLiftedFanTriangle S i (t.1,γ^k * t.2)) := by
  let B := conjugator (γ : SL(2, ℝ)) hγ
  let L := translationLength (γ : SL(2, ℝ))
  have hMove := actual_origin_axial_deck_moves_interior S i (γ^k) t
    (klein (B • axis w)) (klein_norm_lt_one _) h
  rw [kleinAction_klein,Subgroup.coe_zpow] at hMove
  have hShift := zpow_smul_axis (γ : SL(2, ℝ)) (hyperbolicAxis _ hγ) L
    (hyperbolicAxis_translates _ hγ) k w
  change ((γ : SL(2, ℝ))^k) • (B • axis w) = B • axis (w + k * L) at hShift
  change klein (((γ : SL(2, ℝ))^k) • (B • axis w)) ∈ _ at hMove
  rwa [hShift] at hMove

/-- The integer shift is the literal deck action on the true lifted
tile and its physical crossing interval in either direction. -/
theorem actual_origin_axial_tile_zpow_period_shift_iff
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (k : ℤ) (t : Cell) (w : ℝ) :
    let B := conjugator (γ : SL(2, ℝ)) hγ
    let L := translationLength (γ : SL(2, ℝ))
    klein (B • axis w) ∈ interior (actualOriginLiftedFanTriangle S i t) ↔
      klein (B • axis (w + k * L)) ∈
        interior (actualOriginLiftedFanTriangle S i (t.1,γ^k * t.2)) := by
  intro B L
  constructor
  · exact actual_origin_axial_zpow_moves_tile S i γ hγ k t w
  · intro h
    have hMove := actual_origin_axial_zpow_moves_tile S i γ hγ (-k) (t.1,γ^k * t.2) (w + k * L) h
    have hw : w + (k : ℝ)*L + ((-k : ℤ) : ℝ)*L = w := by push_cast; ring
    rw [hw] at hMove
    simpa only [zpow_neg,inv_mul_cancel_left,Prod.eta] using hMove

private theorem actual_origin_open_period_shift_injective (a L w : ℝ)
    (hL : 0 < L) {j k : ℤ} (hj : w + j * L ∈ Ioo a (a + L))
    (hk : w + k * L ∈ Ioo a (a + L)) : j = k := by
  have h (x y : ℤ) (hxy : x < y) (hx : w+x*L ∈ Ioo a (a + L)) (hy : w+y*L ∈ Ioo a (a + L)) :
      False := by
    have h₁ : (x : ℝ)+1 ≤ (y : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hxy)
    have h₂ := mul_le_mul_of_nonneg_right h₁ hL.le
    linarith only [hx.1,hy.2,h₂]
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · exact (h j k hjk hj hk).elim
  · exact hjk
  · exact (h k j hjk hk hj).elim

/-- Every actual lifted tile meeting a cuff is moved into its open
period by exactly one power of that same true primitive deck element. -/
theorem actual_origin_axial_tile_unique_deck_period_representative
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (a : ℝ) (s : ActualOriginLiftedDirectedSide S i)
    (hs : ActualOriginAxialSideCrosses S i (conjugator _ hγ) s a)
    (t : Cell) (hNe : ∃ w, klein (conjugator _ hγ • axis w) ∈
      interior (actualOriginLiftedFanTriangle S i t)) :
    let B := conjugator (γ : SL(2, ℝ)) hγ
    let L := translationLength (γ : SL(2, ℝ))
    ∃! k : ℤ, ∃ r ∈ Ioo a (a + L),
      klein (B • axis r) ∈ interior (actualOriginLiftedFanTriangle S i (t.1,γ^k * t.2)) := by
  intro B L
  obtain ⟨k,hK,_⟩ := actual_origin_axial_tile_unique_open_period S i γ hγ a s hs t hNe
  obtain ⟨w,hw⟩ := hNe
  refine ⟨k,⟨w + k * L,hK w hw,?_⟩,?_⟩
  · exact (actual_origin_axial_tile_zpow_period_shift_iff S i γ hγ k t w).mp hw
  · rintro j ⟨r,hr,ht⟩
    let u := r - j * L
    have hu : u+(j : ℝ)*L = r := sub_add_cancel _ _
    have hAt : klein (B • axis u) ∈ interior (actualOriginLiftedFanTriangle S i t) := by
      apply (actual_origin_axial_tile_zpow_period_shift_iff S i γ hγ j t u).mpr
      change klein (B • axis (u+j*L)) ∈ _
      rwa [hu]
    apply actual_origin_open_period_shift_injective a L u (translationLength_pos _ hγ)
    · rwa [hu]
    · exact hK u hAt

end WP.V5.Brownian.BC
