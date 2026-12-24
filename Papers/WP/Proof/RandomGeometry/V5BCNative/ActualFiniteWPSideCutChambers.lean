import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNSideWallContact
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCutCuspChambers
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCutPathWallSigns
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNMarkedCutPathWalls

/-! The actual chamber path of a quotient side has precisely the physically
crossed lifted walls, in the original unchanged deck plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Stage1.CuspFourier
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis (inFrame)
open WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local.ConformalWitness.CuspDiskFamily (isParabolicPSL_ne_one)

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "A[" a "]" => (fun _ : Fin 1 => a)

include S in
/-- A normalized physical cusp row fixes exactly one original chamber, and
its original pole is in that chamber's Klein closure and off every wall. -/
theorem actual_origin_wp_cusp_row_cut_chamber (a : PSLAxis Δ)
    (d : Deck Δ) (hp : IsParabolicPSL (d : PSL2)) (M : SL(2, ℝ))
    (hM : project M * (d : PSL2) * (project M)⁻¹ = project (unipotent 1)) :
    ∃ v : CutTree.Vertex Δ A[a], d • v = v ∧
      originKleinPole M ∈ closure (klein '' CutTree.componentRegion Δ A[a] v) ∧
      ∀ L : LiftedWall Δ A[a], wallAffine Δ A[a] L (originKleinPole M) ≠ 0 := by
  let _ := S.discrete
  let _ := S.free
  let g := S.lift.equivalence.symm d
  have hg : g ≠ 1 := by
    intro h
    have he := congrArg S.lift.equivalence h
    rw [MulEquiv.apply_symm_apply,map_one] at he
    exact isParabolicPSL_ne_one hp (congrArg Subtype.val he)
  have hPG : project (g : SL(2, ℝ)) = (d : PSL2) := by
    change (QuotientGroup.mk (g : SL(2, ℝ)) : PSL2) = _
    rw [S.lift.projects,S.lift.equivalence.apply_symm_apply]
  have hP : project (inFrame M⁻¹ (g : SL(2, ℝ))) = project (unipotent 1) := by
    simpa only [inFrame,map_mul,map_inv,inv_inv,hPG] using hM
  have hSigned : inFrame M⁻¹ (g : SL(2, ℝ)) = unipotent 1 ∨
      inFrame M⁻¹ (g : SL(2, ℝ)) = -(unipotent 1) :=
    sl2_eq_or_eq_neg_of_projective_eq _ _ hP.symm
  obtain ⟨v,_,_,_,hv,hPole,hOff⟩ := actual_origin_cut_parabolic_chamber Δ S.lift A[a]
    g hg M⁻¹ 1 one_ne_zero hSigned
  rw [show S.lift.equivalence g = d from S.lift.equivalence.apply_symm_apply d] at hv
  rw [originKleinPole_eq_actual_ideal_point]
  exact ⟨v,hv,hPole,hOff⟩

/-- Every dart of this true quotient side's chamber path gives one actual
physical contact of the same quotient triangle. -/
theorem actual_origin_wp_cut_path_dart_contact (a : PSLAxis Δ) (hCut : IsSimpleCut Δ A[a])
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (hWord : S.lift.equivalence γ = a.deck)
    (t : ActualOriginQuotientFanCell S i) (j : Fin 3)
    (M N : SL(2, ℝ)) (hM : originKleinPole M = actualOriginQuotientFanVertex S i t j)
    (hN : originKleinPole N = actualOriginQuotientFanVertex S i t (j + 1))
    (hMN : originKleinPole M ≠ originKleinPole N)
    {x y : CutTree.Vertex Δ A[a]} (p : (dualGraph Δ A[a]).Walk x y) (hp : p.IsPath)
    (hX : originKleinPole M ∈ closure (klein '' CutTree.componentRegion Δ A[a] x))
    (hY : originKleinPole N ∈ closure (klein '' CutTree.componentRegion Δ A[a] y))
    (hMX : ∀ L : LiftedWall Δ A[a], wallAffine Δ A[a] L (originKleinPole M) ≠ 0)
    (hNY : ∀ L : LiftedWall Δ A[a], wallAffine Δ A[a] L (originKleinPole N) ≠ 0)
    (b : (dualGraph Δ A[a]).Dart) (hb : b ∈ p.darts) :
    ∃ c : ActualOriginAxialBaseWallContacts S i a,
      c.val = (t,actualOriginCutDartWall A[a] b) := by
  let L := actualOriginCutDartWall A[a] b
  obtain ⟨g,hg⟩ : ∃ g : Deck Δ, L = orderedLiftedWall Δ A[a] 0 g := by
    obtain ⟨r,g,hg⟩ := L.property
    have hr : r = 0 := Subsingleton.elim _ _
    subst r
    exact ⟨g,Subtype.ext hg⟩
  obtain ⟨u,v,huv,_,_,hu,hv,_⟩ := wall_two_chambers Δ A[a] hCut L
  have hPath : L ∈ p.darts.map (actualOriginCutDartWall A[a]) := List.mem_map.mpr ⟨b,hb,rfl⟩
  have hEdge := (actual_origin_cut_walk_wall_mem_iff_edge A[a] hCut L huv hu hv p).mp hPath
  have hM₀ : ‖originKleinPole M‖ ≤ 1 := (originKleinPole_norm M).le
  have hN₀ : ‖originKleinPole N‖ ≤ 1 := (originKleinPole_norm N).le
  obtain ⟨z,hz,hSide⟩ := (actual_origin_cut_ideal_chord_hits_iff_path_edge Δ A[a] hCut L huv hu hv
    p hp hMN hM₀ hN₀ hX hY (hMX L) (hNY L)).mp hEdge
  rw [hg] at hz
  have hSide' : klein z ∈ openSegment ℝ (actualOriginLiftedFanVertex S i (t, 1) j)
      (actualOriginLiftedFanVertex S i (t, 1) (j+1)) := by
    rwa [actual_origin_lifted_base_vertex_eq,actual_origin_lifted_base_vertex_eq,←hM,←hN]
  obtain ⟨c,hc⟩ := actual_origin_fn_side_crossed_wall_is_tile_contact S i a γ hγ hWord
    t j g z hz hSide'
  exact ⟨c,hc.trans (congrArg (fun w => (t,w)) hg.symm)⟩

end WP.V5.Brownian.BC
