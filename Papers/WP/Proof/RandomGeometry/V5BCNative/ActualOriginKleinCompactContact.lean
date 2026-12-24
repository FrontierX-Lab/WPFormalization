import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginGenericKleinEnvelope
import Mathlib.Analysis.Convex.Caratheodory

/-! The actual planar contact hull is already compact. Every finite
point on the intrinsic roof belongs to the genuine contact hull. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology BigOperators
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

private theorem complex_isCompact_convexHull (K : Set ℂ) (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  let Points (n : Fin 4) : Set (Fin n.val → ℂ) := {x | ∀ i, x i ∈ K}
  let Weight (n : Fin 4) : Set (Fin n.val → ℝ) := {w | (∀ i, w i ∈ Icc 0 1) ∧ ∑ i, w i = 1}
  let Sum (n : Fin 4) (w : (Fin n.val → ℂ) × (Fin n.val → ℝ)) : ℂ :=
    ∑ i, w.2 i • w.1 i
  let U (n : Fin 4) := Sum n '' (Points n ×ˢ Weight n)
  have hPts (n : Fin 4) : IsCompact (Points n) := isCompact_pi_infinite (fun _ => hK)
  have hWgt (n : Fin 4) : IsCompact (Weight n) := by
    change IsCompact ({w : Fin n.val → ℝ | ∀ i, w i ∈ Icc 0 1} ∩ {w | ∑ i, w i = 1})
    exact (isCompact_pi_infinite (fun _ => isCompact_Icc)).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  have hU (n : Fin 4) : IsCompact (U n) :=
    ((hPts n).prod (hWgt n)).image (by dsimp only [Sum]; fun_prop)
  have hEq : convexHull ℝ K = ⋃ n : Fin 4, U n := by
    ext y
    constructor
    · intro hy
      obtain ⟨ι,inst,z,w,hz,hInd,hw,hSum,hY⟩ := eq_pos_convex_span_of_mem_convexHull hy
      let := inst
      have hN : Fintype.card ι ≤ 3 := calc
        Fintype.card ι ≤ _ := hInd.card_le_finrank_succ
        _ ≤ Module.finrank ℝ ℂ + 1 := Nat.add_le_add_right (Submodule.finrank_le _) _
        _ = 3 := by rw [Complex.finrank_real_complex]
      let n : Fin 4 := ⟨Fintype.card ι, by omega⟩
      let e : ι ≃ Fin n.val := Fintype.equivFin _
      let Z (i : Fin n.val) := z (e.symm i)
      let W (i : Fin n.val) := w (e.symm i)
      have hZ : Z ∈ Points n := fun i => hz ⟨e.symm i,rfl⟩
      have hBound (i : ι) : w i ≤ 1 := by
        rw [←hSum]
        exact Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i)
      have hW : W ∈ Weight n := by
        refine ⟨fun i => ⟨(hw (e.symm i)).le,hBound (e.symm i)⟩,?_⟩
        change (∑ i, (fun j => w j) (e.symm i)) = 1
        rw [Equiv.sum_comp e.symm,hSum]
      apply mem_iUnion.mpr
      refine ⟨n,⟨(Z,W),⟨hZ,hW⟩,?_⟩⟩
      change (∑ i, (fun j => w j • z j) (e.symm i)) = y
      exact (Equiv.sum_comp e.symm (fun j => w j • z j)).trans hY
    · rintro hy
      obtain ⟨n,⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩⟩ := mem_iUnion.mp hy
      exact mem_convexHull_of_exists_fintype w z (fun i => (hw.1 i).1) hw.2 hz rfl
  rw [hEq]
  exact isCompact_iUnion hU

/-- A finite point of the actual origin affine roof is in the convex
hull of its true ideal contacts, including actual null directions. -/
theorem actual_origin_envelope_point_in_contact_hull (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (q : ℂ) (hq : ‖q‖ < 1) :
    let W := originKleinBoundaryWeight Γ P
    ∃ a b c : ℝ,
      let X (u : ℂ) := a + b * u.re + c * u.im
      (∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u) ∧ 0 < X q ∧
      X q = sInf (originKleinBoundaryMajorantValues W q) ∧
      q ∈ convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = X u} := by
  intro W
  obtain ⟨a,b,c,hSup,hPos,hInf,hHull⟩ :=
    actual_origin_envelope_point_in_closed_contact_hull Γ P p hp hForm q hq
  let X (u : ℂ) := a + b * u.re + c * u.im
  let C := {u : ℂ | ‖u‖ = 1 ∧ W u = X u}
  have hX : Continuous X := by dsimp only [X]; fun_prop
  have hW := actual_origin_boundary_weight_upperSemicontinuous Γ P p hp hForm
  have hHyp : IsClosed {v : ℂ × ℝ | v.2 ≤ W v.1} := hW.IsClosed_hypograph
  have hClosed : IsClosed {u | X u ≤ W u} :=
    hHyp.preimage (continuous_id.prodMk hX)
  have hC : IsCompact C := by
    have hEq : C = sphere (0 : ℂ) 1 ∩ {u | X u ≤ W u} := by
      ext u
      simp only [C,Set.mem_ofPred_eq,mem_inter_iff,mem_sphere,dist_zero_right]
      exact and_congr_right (fun hu => ⟨fun h => h.ge,fun h => le_antisymm (hSup u hu) h⟩)
    rw [hEq]
    exact (isCompact_sphere _ _).inter_right hClosed
  have hc := (complex_isCompact_convexHull C hC).isClosed.closure_eq
  change q ∈ closure (convexHull ℝ C) at hHull
  rw [hc] at hHull
  exact ⟨a,b,c,hSup,hPos,hInf,hHull⟩

end WP.V5.Brownian.BC
