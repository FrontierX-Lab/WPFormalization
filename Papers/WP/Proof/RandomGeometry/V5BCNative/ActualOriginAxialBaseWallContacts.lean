import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialTileOrbitTransport
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallPermutation

/-! A true lifted wall meeting an untranslated quotient tile is equivalent
to a lifted tile meeting the chosen original cuff axis. The ambiguity
is precisely the cyclic stabilizer of the original primitive cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicGaussBonnet

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "F" => S.lift.equivalence
local notation "Cell" => ActualOriginLiftedFanCell S i
local notation "C[" a "]" => (fun _ : Fin 1 => a)

/-- Actual lifted-cuff incidences on the original untranslated
representatives of all quotient triangles. -/
def ActualOriginAxialBaseWallContacts (a : PSLAxis Δ) :=
  {p : ActualOriginQuotientFanCell S i × LiftedWall Δ C[a] //
    ∃ z ∈ p.2.val, klein z ∈ interior (actualOriginLiftedFanTriangle S i (p.1,1))}

/-- Equal named inverse-deck lifts of the same primitive cuff are
exactly left multiplication by its actual primitive deck powers. -/
theorem actual_origin_axial_inverse_deck_wall_eq_iff (a : PSLAxis Δ)
    (γ : Γ) (hγ : (F) γ = a.deck) (g h : Γ) :
    orderedLiftedWall Δ C[a] 0 ((F) g⁻¹) = orderedLiftedWall Δ C[a] 0 ((F) h⁻¹) ↔
      ∃ k : ℤ, h = γ^k * g := by
  rw [orderedLiftedWall_eq_same_label_iff]
  rw [map_inv,map_inv,inv_inv,←map_inv,←map_mul,←hγ]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    have hx : h*g⁻¹ = γ^k := (F).injective (by rw [map_zpow]; exact hk.symm)
    calc
      h = (h*g⁻¹)*g := by group
      _ = _ := by rw [hx]
  · rintro ⟨k,rfl⟩
    refine ⟨k,?_⟩
    change (F) γ ^ k = (F) (γ^k * g * g⁻¹)
    rw [←map_zpow,mul_inv_cancel_right]

private theorem actual_origin_axial_axis_eq_of_lifted_word (a : PSLAxis Δ)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (hWord : (F) γ = a.deck) :
    range a.axis = range (hyperbolicAxis (γ : SL(2, ℝ)) hγ) := by
  apply WP.Geometry.HyperbolicModel.Axial.Uniqueness.range_axis_eq _ hγ
    a.axis a.isometry a.period a.period_pos
  intro w
  change (QuotientGroup.mk (γ : SL(2, ℝ)) : PSL2) • a.axis w = _
  rw [S.lift.projects γ,hWord,a.translates]

/-- The true cuff crosses the interior of a given lifted tile exactly
when its named inverse-deck wall crosses the original base triangle. -/
theorem actual_origin_axial_tile_contact_iff_base_wall
    (a : PSLAxis Δ) (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hWord : (F) γ = a.deck) (t : Cell) :
    (∃ w, klein (conjugator _ hγ • axis w) ∈ interior (actualOriginLiftedFanTriangle S i t)) ↔
    ∃ z ∈ (orderedLiftedWall Δ C[a] 0 ((F) t.2⁻¹)).val,
      klein z ∈ interior (actualOriginLiftedFanTriangle S i (t.1,1)) := by
  let A := (t.2 : SL(2, ℝ))
  let ζ := hyperbolicAxis (γ : SL(2, ℝ)) hγ
  have hAxis := actual_origin_axial_axis_eq_of_lifted_word S a γ hγ hWord
  have hAct (g : Γ) (x : ℍ) : ((F) g : PSL2) • x = (g : SL(2, ℝ)) • x := by
    rw [←S.lift.projects g]
    rfl
  constructor
  · rintro ⟨w,hw⟩
    let x := ζ w
    let z := A⁻¹ • x
    have hx : x ∈ range a.axis := hAxis.symm ▸ mem_range_self w
    refine ⟨z,⟨x,hx,hAct t.2⁻¹ x⟩,?_⟩
    have hM := actual_origin_axial_deck_moves_interior S i t.2⁻¹ t (klein x)
      (klein_norm_lt_one _) hw
    rw [kleinAction_klein,inv_mul_cancel] at hM
    exact hM
  · rintro ⟨z,⟨x,hx,hxz⟩,hz⟩
    have hx' : x ∈ range ζ := hAxis ▸ hx
    obtain ⟨w,hw⟩ := hx'
    refine ⟨w,?_⟩
    have hM := actual_origin_axial_deck_moves_interior S i t.2 (t.1,1) (klein z)
      (klein_norm_lt_one _) hz
    have hZ : A • z = ζ w := by
      change ((F) t.2⁻¹ : PSL2) • x = z at hxz
      rw [←hxz,hAct t.2⁻¹ x]
      change A • (A⁻¹ • x) = ζ w
      rw [smul_inv_smul,hw]
    rw [kleinAction_klein,mul_one] at hM
    change klein (A • z) ∈ interior (actualOriginLiftedFanTriangle S i t) at hM
    rwa [hZ] at hM

end WP.V5.Brownian.BC
