import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNPhysicalTileCrossings
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialBaseWallContacts

/-! Every lifted cuff wall contributing to an original side derivative
occurs among the actual original quotient-tile contacts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet WP.Geometry.RetainedSides WP.Geometry.EuclideanConvexFan

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "F" => S.lift.equivalence
local notation "Cell" => ActualOriginLiftedFanCell S i
local notation "C[" a "]" => (fun _ : Fin 1 => a)

/-- A true marked lifted cuff side crossing of the untranslated tile is
counted by the genuine interior wall-contact equivalence. -/
theorem actual_origin_fn_side_crossed_wall_is_tile_contact
    (a : PSLAxis Δ) (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hWord : (F) γ = a.deck)
    (t : ActualOriginQuotientFanCell S i) (j : Fin 3) (d : Deck Δ)
    (z : ℍ) (hz : z ∈ (orderedLiftedWall Δ C[a] 0 d).val)
    (hSide : klein z ∈ openSegment ℝ (actualOriginLiftedFanVertex S i (t, 1) j)
      (actualOriginLiftedFanVertex S i (t, 1) (j + 1))) :
    ∃ c : ActualOriginAxialBaseWallContacts S i a,
      c.val = (t,orderedLiftedWall Δ C[a] 0 d) := by
  let v := actualOriginLiftedFanVertex S i (t, 1)
  let g := (F).symm d⁻¹
  let A := (g : SL(2, ℝ))
  let G := Matrix.SpecialLinearGroup.mapGL ℝ A
  let B := conjugator (γ : SL(2, ℝ)) hγ
  let ζ := hyperbolicAxis (γ : SL(2, ℝ)) hγ
  have hg : (F) g⁻¹ = d := by simp [g]
  have hAxis : range a.axis = range ζ := by
    apply WP.Geometry.HyperbolicModel.Axial.Uniqueness.range_axis_eq _ hγ
      a.axis a.isometry a.period a.period_pos
    intro w
    change (QuotientGroup.mk (γ : SL(2, ℝ)) : PSL2) • a.axis w = _
    rw [S.lift.projects γ,hWord,a.translates]
  obtain ⟨x,hx,hxz⟩ := hz
  change (d : PSL2) • x = z at hxz
  have hx' : x ∈ range ζ := hAxis ▸ hx
  obtain ⟨r,hr⟩ := hx'
  have hAct : A • z = B • axis r := by
    have hD : (QuotientGroup.mk A : PSL2) = (d : PSL2)⁻¹ := by
      rw [S.lift.projects g]
      change ((F) g : PSL2) = (d : PSL2)⁻¹
      exact congrArg Subtype.val ((F).apply_symm_apply d⁻¹)
    change (QuotientGroup.mk A : PSL2) • z = ζ r
    rw [hD,←hxz,inv_smul_smul,hr]
  have hMove (k : Fin 3) : kleinAction G (v k) = actualOriginLiftedFanVertex S i (t,g) k := by
    change kleinAction G (actualOriginLiftedFanVertex S i (t, 1) k) = _
    rw [actual_origin_lifted_base_vertex_eq,actual_origin_lifted_fan_vertex_eq_deck]
  have hV := (actual_origin_lifted_fan_vertex_geometry S i (t, 1)).1
  have hSegment := (kleinAction_mem_segment_iff G (v j) (v (j + 1)) (klein z)
    (hV j).le (hV (j + 1)).le (klein_norm_lt_one _).le).mpr
      (openSegment_subset_segment ℝ _ _ hSide)
  rw [kleinAction_klein] at hSegment
  change klein (A • z) ∈ segment ℝ (kleinAction G (v j)) (kleinAction G (v (j + 1))) at hSegment
  rw [hAct,hMove,hMove] at hSegment
  have hNe (k : Fin 3) : actualOriginLiftedFanVertex S i (t,g) k ≠ klein (B • axis r) := by
    intro he
    have h := (actual_origin_lifted_fan_vertex_geometry S i (t,g)).1 k
    rw [he] at h
    exact (klein_norm_lt_one (B • axis r)).ne h
  have hHit : ActualOriginAxialSideCrosses S i B ((t,g),j) r :=
    mem_openSegment_of_ne_left_right (hNe j) (hNe (j + 1)) hSegment
  have ht := actual_origin_fn_axial_side_crossing_enters_tile S i γ hγ (t,g) j r hHit
  have hc := (actual_origin_axial_tile_contact_iff_base_wall S i a γ hγ hWord (t,g)).mp ht
  change ∃ y ∈ (orderedLiftedWall Δ C[a] 0 ((F) g⁻¹)).val,
    klein y ∈ interior (actualOriginLiftedFanTriangle S i (t, 1)) at hc
  rw [hg] at hc
  exact ⟨⟨(t,orderedLiftedWall Δ C[a] 0 d),hc⟩,rfl⟩

end WP.V5.Brownian.BC
