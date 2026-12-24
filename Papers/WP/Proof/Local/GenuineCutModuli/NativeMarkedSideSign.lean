import Papers.WP.Proof.Local.GenuineCutModuli.NativeMarkedSideAngularReadout
import Papers.WP.Proof.Local.GenuineCutModuli.ActualCuffLiftedPhase
import Papers.WP.Proof.Local.GenuineCutModuli.ActualOppositeCuffOrientation

/-! For the original named axially cut seams an oriented affine comparison
has positive angle exactly when the named transverse side is unchanged. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing

open WP.Geometry.HyperbolicCusps PrimitiveAxisBridge MarkedCut PhysicalCuspLabels
open ConvexDomain FiniteCut.GlobalFactory IntrinsicBoundary WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Stage1.FermiCollar WP.V5.Local.MarkedReference WP.V5.Local.FN WP.Topology

variable (Δ Λ : Subgroup SL(2, ℝ))
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  {n r m l : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
  (η : Fin l → Classes.Primitive Λ) (ji : Injective η)
  (js : ∀ e, InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ (η e)).axis)
    (Ico 0 (Classes.length Λ (η e))))
  (jd : ∀ i j, i ≠ j → Disjoint (Classes.trace Λ (η i)) (Classes.trace Λ (η j)))
  (jf : OrbitSurface.area Λ univ ≠ ⊤) (γ : Fin m ≃ ParabolicCuspClass Λ)

local notation "F" => orderedCut Δ κ
local notation "F'" => orderedCut Λ η
local notation "a" e:max j:max => sideIndex Δ κ hi hs hd hf β e j
local notation "a'" e:max j:max => sideIndex Λ η ji js jd jf γ e j
local notation "z" e:max j:max => GlobalFactory.lift Δ F ((componentEquiv Δ κ hi hs hd hf β).symm (a e j))
local notation "z'" e:max j:max => GlobalFactory.lift Λ F' ((componentEquiv Λ η ji js jd jf γ).symm (a' e j))
local notation "D" e:max j:max => pieceGroup Δ F (z e j)
local notation "D'" e:max j:max => pieceGroup Λ F' (z' e j)
local notation "C" e:max j:max => pieceDomain Δ F (z e j)
local notation "C'" e:max j:max => pieceDomain Λ F' (z' e j)
local notation "L" e:max => Classes.length Δ (κ e)
local notation "L'" e:max => Classes.length Λ (η e)
local notation "χ" => sidePoint Δ κ hi hs hd hf β
local notation "χ'" => sidePoint Λ η ji js jd jf γ

/-- With positive arclength on the two original seam representatives,
an orientation preserving native comparison forces the signed affine
slope to be the sign of its half-side permutation. -/
theorem marked_side_oriented_angle_sign (e : Fin r) (j : Fin 2) (e' : Fin l) (j' : Fin 2)
    (f : Space (D e j) (C e j) ≃ₜ Space (D' e' j') (C' e' j'))
    (G : ℍ ≃ₜ ℍ) (hIso : IsotopicToIdentity G)
    (hMap : MapsTo G (cutComponent Δ F (z e j)) (cutComponent Λ F' (z' e' j')))
    (hProj : ∀ p : C e j, OrbitSurface.projection (D' e' j') (G p.val) =
      (f (restrictedProjection (D e j) (C e j) p)).val)
    (s : ℤ) (hS : s = 1 ∨ s = -1)
    (hAngle : ∀ t : AddCircle (L e), f (χ e j t) = χ' e' j'
      (AddCircle.homeomorphAddCircle (L e) (L' e') (Classes.length_pos Δ (κ e)).ne'
        (Classes.length_pos Λ (η e')).ne' (s • t))) :
    s = if finTwoEquiv j = finTwoEquiv j' then 1 else -1 := by
  let P := actualCutLiftFrame Δ (κ e) (sideDeck Δ κ hi hs hd hf β e j)
  let Q := actualCutLiftFrame Λ (η e') (sideDeck Λ η ji js jd jf γ e' j')
  let u := cutLiftAxis Δ (κ e) (sideDeck Δ κ hi hs hd hf β e j)
  let v := cutLiftAxis Λ (η e') (sideDeck Λ η ji js jd jf γ e' j')
  let A : ℝ := (s : ℝ) * ((L e)⁻¹ * L' e')
  have hScale : 0 < (L e)⁻¹ * L' e' := mul_pos (inv_pos.mpr (Classes.length_pos Δ (κ e)))
    (Classes.length_pos Λ (η e'))
  have hA : A ≠ 0 := by rcases hS with h | h <;> simp [A,h,hScale.ne']
  have hU (t : ℝ) : u t ∈ C e j :=
    (pieceDomain_closed Δ F (z e j)).frontier_subset ((sideLine_frontier Δ κ hi hs hd hf β e j)
      ((mem_axisLift Δ (κ e) (sideDeck Δ κ hi hs hd hf β e j) (u t)).2 ⟨t,rfl⟩))
  have hQuotient (t : ℝ) : OrbitSurface.projection (D' e' j') (G (u t)) =
      OrbitSurface.projection (D' e' j') (v (A*t+0)) := by
    have hp := hProj ⟨u t,hU t⟩
    have hSource : restrictedProjection (D e j) (C e j) ⟨u t,hU t⟩ = χ e j (t : AddCircle (L e)) :=
      Subtype.ext (sideCircle_value Δ κ hi hs hd hf β e j t).symm
    rw [hSource,hAngle,← AddCircle.coe_zsmul,AddCircle.homeomorphAddCircle_apply_mk] at hp
    have hReal : (s • t) * ((L e)⁻¹ * L' e') = A*t+0 := by
      rw [zsmul_eq_mul]
      dsimp only [A]
      ring
    rw [hReal] at hp
    exact hp.trans (sideCircle_value Λ η ji js jd jf γ e' j' (A*t+0))
  let i := sideRawLift Δ κ hi hs hd hf β e j
  let i' := sideRawLift Λ η ji js jd jf γ e' j'
  have hiC : i.val.1.val = κ e := sideRawLift_class Δ κ hi hs hd hf β e j
  have hiC' : i'.val.1.val = η e' := sideRawLift_class Λ η ji js jd jf γ e' j'
  have hAxis := original_framed_cut_axis_lift_affine Δ F (z e j) i Λ F' (z' e' j') i' G A 0
  have hUV : ∀ t, OrbitSurface.projection (D' e' j')
      (G (cutLiftAxis Δ i.val.1.val i.val.2 t)) = OrbitSurface.projection (D' e' j')
        (cutLiftAxis Λ i'.val.1.val i'.val.2 (A*t+0)) := by
    intro t
    rw [hiC,hiC']
    exact hQuotient t
  obtain ⟨δ,b,hb⟩ := hAxis hUV
  have hB (t : ℝ) : G (P • Axial.axis t) = ((δ : SL(2,ℝ)) * Q) • Axial.axis (A*t+b) := by
    have h := hb t
    rw [hiC,hiC'] at h
    exact h
  let x := z e j
  have hx : x ∈ cutComponent Δ F (z e j) := mem_cutComponent Δ F x (lift_mem Δ F _)
  let y : ℍ := (δ⁻¹ : D' e' j') • G x
  have hy : y ∈ cutComponent Λ F' (z' e' j') :=
    pieceComponent_invariant Λ F' (z' e' j') (δ⁻¹) (G x) (hMap hx)
  let X := (P⁻¹ • x).re
  let Y := (Q⁻¹ • y).re
  have hX : if finTwoEquiv j then X < 0 else 0 < X :=
    marked_side_actual_frame_sign Δ κ hi hs hd hf β e j x hx
  have hY : if finTwoEquiv j' then Y < 0 else 0 < Y :=
    marked_side_actual_frame_sign Λ η ji js jd jf γ e' j' y hy
  have hxne : X ≠ 0 := by
    cases hb : finTwoEquiv j with
    | false => exact (show 0 < X by simpa [hb] using hX).ne'
    | true => exact (show X < 0 by simpa [hb] using hX).ne
  have hSigned := original_plane_cuff_affine_slope_controls_side P
    ((δ : SL(2,ℝ)) * Q) G hIso A b hA hB x hxne
  rw [mul_inv_rev,mul_smul] at hSigned
  have hPos : 0 < A * (X * Y) := by
    change 0 < (A * X) * Y at hSigned
    rwa [mul_assoc] at hSigned
  have hSame : 0 < X*Y ↔ finTwoEquiv j = finTwoEquiv j' := by
    cases h₀ : finTwoEquiv j <;> cases h₁ : finTwoEquiv j' <;> simp [h₀,h₁] at hX hY ⊢
    · exact mul_pos hX hY
    · exact (mul_neg_of_pos_of_neg hX hY).le
    · exact (mul_neg_of_neg_of_pos hX hY).le
    · exact mul_pos_of_neg_of_neg hX hY
  have hPosSign : 0 < A ↔ s = 1 := by rcases hS with h | h <;> simp [A,h,hScale,hScale.not_gt]
  have hPosPair : 0 < A ↔ 0 < X*Y := by
    rcases mul_pos_iff.mp hPos with h | h
    · simp [h.1,h.2]
    · simp [h.1.not_gt,h.2.not_gt]
  by_cases h : finTwoEquiv j = finTwoEquiv j'
  · simpa only [ite_eq_left h] using hPosSign.mp (hPosPair.mpr (hSame.mpr h))
  · rw [ite_eq_right h]
    rcases hS with hOne | hNeg
    · exact (h (hSame.mp (hPosPair.mp (hPosSign.mpr hOne)))).elim
    · exact hNeg

end WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
