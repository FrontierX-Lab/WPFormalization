import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialTileOrbitTransport

/-! The two period endpoints are connected by the literal opposite sides:
the final actual tile is paired to the true deck translate of the first. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicGaussBonnet

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginLiftedFanCell S i

/-- The closing physical step of a cuff period pairs the final original
triangle with the actual deck translate of the first original triangle. -/
theorem actual_origin_axial_period_closing_step
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (r : ℝ) (s : ActualOriginLiftedDirectedSide S i)
    (hs : ActualOriginAxialSideCrosses S i (conjugator _ hγ) s r)
    {N : ℕ} (p : Fin (N + 2) → ℝ) (t : Fin (N + 1) → Cell)
    (hp : StrictMono p) (hP₀ : p 0 = r)
    (hP₁ : p (Fin.last (N + 1)) = r + translationLength (γ : SL(2, ℝ)))
    (hIn : ∀ j : Fin (N + 1), ∀ w ∈ Ioo (p j.castSucc) (p j.succ),
      klein (conjugator _ hγ • axis w) ∈ interior (actualOriginLiftedFanTriangle S i (t j))) :
    ActualOriginLiftedFanStep S i (t (Fin.last N)) ((t 0).1,γ*(t 0).2) := by
  let B := conjugator (γ : SL(2, ℝ)) hγ
  let L := translationLength (γ : SL(2, ℝ))
  let a := p (Fin.last N).castSucc
  let b := r + L
  let c := p (0 : Fin (N + 1)).succ + L
  have hEnd : p (Fin.last N).succ = b := hP₁
  have hab : a < b := by
    rw [←hEnd]
    exact hp (show (Fin.last N).castSucc < (Fin.last N).succ by simp [Fin.lt_def])
  have hbc : b < c := by
    have h := hp (show (0 : Fin (N + 1)).castSucc < (0 : Fin (N + 1)).succ by
      simp)
    have hStart : p (0 : Fin (N + 1)).castSucc = r := hP₀
    rw [hStart] at h
    change r + L < p (0 : Fin (N + 1)).succ + L
    linarith only [h]
  have hs₁ := (actual_origin_axial_crossing_deck_period S i γ hγ s r).mp hs
  have hLeft (w : ℝ) (hw : w ∈ Ioo a b) :
      klein (B • axis w) ∈ interior (actualOriginLiftedFanTriangle S i (t (Fin.last N))) :=
    hIn (Fin.last N) w (hEnd.symm ▸ hw)
  have hRight (w : ℝ) (hw : w ∈ Ioo b c) :
      klein (B • axis w) ∈ interior (actualOriginLiftedFanTriangle S i ((t 0).1,γ*(t 0).2)) := by
    let u := w - L
    have hU : u ∈ Ioo (p (0 : Fin (N + 1)).castSucc) (p (0 : Fin (N + 1)).succ) := by
      have hStart : p (0 : Fin (N + 1)).castSucc = r := hP₀
      change r + L < w ∧ w < p (0 : Fin (N + 1)).succ + L at hw
      rw [hStart]
      exact ⟨lt_sub_iff_add_lt.mpr hw.1,sub_lt_iff_lt_add.mpr hw.2⟩
    have h := (actual_origin_axial_tile_zpow_period_shift_iff S i γ hγ 1 (t 0) u).mp (hIn 0 u hU)
    change klein (B • axis (u + (1 : ℤ) * L)) ∈
      interior (actualOriginLiftedFanTriangle S i ((t 0).1,γ^(1 : ℤ)*(t 0).2)) at h
    simpa only [u,Int.cast_one,one_mul,sub_add_cancel,zpow_one] using h
  exact actual_origin_axial_successive_crossing_is_physical_step S i B a b c hab hbc
    (actualOriginAxialMovedSide S i γ s) hs₁ (t (Fin.last N)) ((t 0).1,γ*(t 0).2) hLeft hRight

end WP.V5.Brownian.BC
