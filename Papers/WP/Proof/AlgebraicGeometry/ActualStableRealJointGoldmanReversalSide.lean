import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReversalSlope

/-! Negative angular speed at every preserved half-side, including loop cuffs. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric Filter Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Reflection

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.Topology PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open RelativeHomeomorphGerm PlanarDiskCollarGerm
open WP.V5.Local.MarkedReference WP.V5.Local.BorderedSource WP.Topology.PlaneIsotopy
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap Filling.Developing.Mirror

open WP.Geometry.HyperbolicCusps PrimitiveAxisBridge MarkedCut PhysicalCuspLabels
open ConvexDomain FiniteCut.GlobalFactory IntrinsicBoundary WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Stage1.FermiCollar WP.V5.Local.MarkedReference WP.V5.Local.FN WP.Topology

open OppositeRegluing

variable (Δ : Subgroup SL(2, ℝ))
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "a" e:max j:max => sideIndex Δ κ hi hs hd hf β e j
local notation "z" e:max j:max =>
  GlobalFactory.lift Δ F ((componentEquiv Δ κ hi hs hd hf β).symm (a e j))
local notation "D" e:max j:max => pieceGroup Δ F (z e j)
local notation "C" e:max j:max => pieceDomain Δ F (z e j)
local notation "L" e:max => Classes.length Δ (κ e)
local notation "χ" => sidePoint Δ κ hi hs hd hf β

theorem negative_side (e : Fin r) (j : Fin 2)
    (f : Space (D e j) (C e j) ≃ₜ Space (D e j) (C e j))
    (G : ℍ ≃ₜ ℍ) (hIso : IsotopicToIdentity (G.trans vertical))
    (hMap : MapsTo G (cutComponent Δ F (z e j)) (cutComponent Δ F (z e j)))
    (hProj : ∀ p : C e j, OrbitSurface.projection (D e j) (G p.val) =
      (f (restrictedProjection (D e j) (C e j) p)).val)
    (s : ℤ) (hS : s = 1 ∨ s = -1)
    (hAngle : ∀ t : AddCircle (L e), f (χ e j t) = χ e j
      (AddCircle.homeomorphAddCircle (L e) (L e) (Classes.length_pos Δ (κ e)).ne'
        (Classes.length_pos Δ (κ e)).ne' (s • t))) :
    s = -1 := by
  let P := actualCutLiftFrame Δ (κ e) (sideDeck Δ κ hi hs hd hf β e j)
  let Q := actualCutLiftFrame Δ (κ e) (sideDeck Δ κ hi hs hd hf β e j)
  let u := cutLiftAxis Δ (κ e) (sideDeck Δ κ hi hs hd hf β e j)
  let v := cutLiftAxis Δ (κ e) (sideDeck Δ κ hi hs hd hf β e j)
  let A : ℝ := (s : ℝ) * ((L e)⁻¹ * L e)
  have hScale : 0 < (L e)⁻¹ * L e := mul_pos (inv_pos.mpr (Classes.length_pos Δ (κ e)))
    (Classes.length_pos Δ (κ e))
  have hA : A ≠ 0 := by rcases hS with h | h <;> simp [A,h,hScale.ne']
  have hU (t : ℝ) : u t ∈ C e j :=
    (pieceDomain_closed Δ F (z e j)).frontier_subset ((sideLine_frontier Δ κ hi hs hd hf β e j)
      ((mem_axisLift Δ (κ e) (sideDeck Δ κ hi hs hd hf β e j) (u t)).2 ⟨t,rfl⟩))
  have hQuotient (t : ℝ) : OrbitSurface.projection (D e j) (G (u t)) =
      OrbitSurface.projection (D e j) (v (A*t+0)) := by
    have hp := hProj ⟨u t,hU t⟩
    have hSource : restrictedProjection (D e j) (C e j) ⟨u t,hU t⟩ = χ e j (t : AddCircle (L e)) :=
      Subtype.ext (sideCircle_value Δ κ hi hs hd hf β e j t).symm
    rw [hSource,hAngle,← AddCircle.coe_zsmul,AddCircle.homeomorphAddCircle_apply_mk] at hp
    have hReal : (s • t) * ((L e)⁻¹ * L e) = A*t+0 := by
      rw [zsmul_eq_mul]
      dsimp only [A]
      ring
    rw [hReal] at hp
    exact hp.trans (sideCircle_value Δ κ hi hs hd hf β e j (A*t+0))
  let i := sideRawLift Δ κ hi hs hd hf β e j
  have hiC : i.val.1.val = κ e := sideRawLift_class Δ κ hi hs hd hf β e j
  have hAxis := original_framed_cut_axis_lift_affine Δ F (z e j) i Δ F (z e j) i G A 0
  have hUV : ∀ t, OrbitSurface.projection (D e j)
      (G (cutLiftAxis Δ i.val.1.val i.val.2 t)) = OrbitSurface.projection (D e j)
        (cutLiftAxis Δ i.val.1.val i.val.2 (A*t+0)) := by
    intro t
    rw [hiC]
    exact hQuotient t
  obtain ⟨δ,b,hb⟩ := hAxis hUV
  have hB (t : ℝ) : G (P • Axial.axis t) = ((δ : SL(2,ℝ)) * Q) • Axial.axis (A*t+b) := by
    have h := hb t
    rw [hiC] at h
    exact h
  let x := z e j
  have hx : x ∈ cutComponent Δ F (z e j) := mem_cutComponent Δ F x (lift_mem Δ F _)
  let y : ℍ := (δ⁻¹ : D e j) • G x
  have hy : y ∈ cutComponent Δ F (z e j) :=
    pieceComponent_invariant Δ F (z e j) (δ⁻¹) (G x) (hMap hx)
  let X := (P⁻¹ • x).re
  let Y := (Q⁻¹ • y).re
  have hX : if finTwoEquiv j then X < 0 else 0 < X :=
    marked_side_actual_frame_sign Δ κ hi hs hd hf β e j x hx
  have hY : if finTwoEquiv j then Y < 0 else 0 < Y :=
    marked_side_actual_frame_sign Δ κ hi hs hd hf β e j y hy
  have hxne : X ≠ 0 := by
    cases hb : finTwoEquiv j with
    | false => exact (show 0 < X by simpa [hb] using hX).ne'
    | true => exact (show X < 0 by simpa [hb] using hX).ne
  have hSigned := negative_affine_sign P ((δ : SL(2,ℝ)) * Q) G hIso A b hA hB x hxne
  rw [mul_inv_rev,mul_smul] at hSigned
  have hNeg : A * (X*Y) < 0 := by
    change (A * X) * Y < 0 at hSigned
    rwa [mul_assoc] at hSigned
  have hxy : 0 < X*Y := by
    cases h : finTwoEquiv j
    · exact mul_pos (by simpa [h] using hX) (by simpa [h] using hY)
    · exact mul_pos_of_neg_of_neg (by simpa [h] using hX) (by simpa [h] using hY)
  rcases hS with h|h
  · exact ((mul_pos (show 0 < A by simpa [A,h] using hScale) hxy).not_ge hNeg.le).elim
  exact h

end Holonomy.Goldman.Periods.Reflection
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
