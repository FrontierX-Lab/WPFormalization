import Papers.WP.Proof.Geometry.ActualEdgeInversion
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- In the original free SL(2,R) action, an element equal to its inverse is the identity.
The inverse matrix formula gives an actual fixed point I; no torsion hypothesis is used. -/
theorem actual_self_inverse_eq_one (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ = γ⁻¹) : γ = 1 := by
  have hm := congrArg (fun δ : Γ => ((δ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) hγ
  have ha := congrFun (congrFun hm 0) 0
  have hb := congrFun (congrFun hm 0) 1
  have hc := congrFun (congrFun hm 1) 0
  simp only [Subgroup.coe_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb hc
  have hfixed : γ • (UpperHalfPlane.I : ℍ) = UpperHalfPlane.I := by
    change (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) • UpperHalfPlane.I = _
    apply (UpperHalfPlane.gl_smul_I_eq_I_iff_of_pos (by simp)).mpr
    constructor
    · exact ha
    · change ((γ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
        -((γ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      linarith
  exact IsCancelSMul.eq_one_of_smul hfixed

/-- A true side cannot be paired with itself.  Such a pairing would force its unique
original nonidentity label to be self-inverse and hence fix an actual point of H2. -/
theorem actualEdgePartner_ne_self (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : actualEdgePartner Γ hf o F hD i ≠ i := by
  intro hh
  have he := actualEdgePartner_label Γ hf o F hD i
  rw [hh] at he
  exact actualEdgeLabel_ne_one Γ hf o F hD i
    (actual_self_inverse_eq_one Γ (actualEdgeLabel Γ hf o F hD i) he)

theorem actualEdgePairing_involutive (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    Function.Involutive (actualEdgePairing Γ hf o F hD) :=
  actualEdgePartner_involutive Γ hf o F hD

theorem actualEdgePairing_ne_self (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : actualEdgePairing Γ hf o F hD i ≠ i :=
  actualEdgePartner_ne_self Γ hf o F hD i

/-- Every ideal point of a paired facet remains an ideal point of the actual partner. -/
theorem actualEdgePairing_ideal_point (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (w : ℂ)
    (hw : w ∈ actualCyclicEdge Γ o F hD i) (hi : ‖w‖ = 1) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ (((actualEdgeLabel Γ hf o F hD i)⁻¹ : Γ) : SL(2, ℝ))
    kleinAction g w ∈ actualCyclicEdge Γ o F hD (actualEdgePairing Γ hf o F hD i) ∧
      ‖kleinAction g w‖ = 1 := by
  dsimp only
  constructor
  · rw [actualEdgePairing_apply, ← actualEdgePartner_whole_facet Γ hf o F hD i]
    exact ⟨w, hw, rfl⟩
  · exact norm_kleinAction_of_norm_one _ w
      (kleinActionDenom_pos_closed _ w hi.le).ne' hi

/-- Actual side-pairing data for the same global Dirichlet polygon and an actual eighth-core
center: unique original labels and a fixed-point-free involutive finite edge permutation,
realized by inverse SL deck transformations on the whole closed facets. -/
theorem exists_actual_dirichlet_edge_involution (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        3 ≤ (dirichletVertices Γ o F).card ∧
        ∃ label : Fin (dirichletVertices Γ o F).card → Γ,
        ∃ pairing : Equiv.Perm (Fin (dirichletVertices Γ o F).card),
          Function.Injective label ∧ Function.Involutive pairing ∧
          ∀ i : Fin (dirichletVertices Γ o F).card,
            label i ∈ F ∧ label i ≠ 1 ∧ pairing i ≠ i ∧
            closedDirichletContact Γ o F (label i) = actualCyclicEdge Γ o F hD i ∧
            (∀ γ : Γ, closedDirichletContact Γ o F γ = actualCyclicEdge Γ o F hD i → γ = label i) ∧
            label (pairing i) = (label i)⁻¹ ∧
            kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (((label i)⁻¹ : Γ) : SL(2, ℝ))) ''
              actualCyclicEdge Γ o F hD i = actualCyclicEdge Γ o F hD (pairing i) := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  refine ⟨o, ho, F, hD, three_le_dirichletVertices_card Γ hf o F hD,
    actualEdgeLabel Γ hf o F hD, actualEdgePairing Γ hf o F hD,
    actualEdgeLabel_injective Γ hf o F hD, actualEdgePairing_involutive Γ hf o F hD, ?_⟩
  intro i
  exact ⟨actualEdgeLabel_mem Γ hf o F hD i, actualEdgeLabel_ne_one Γ hf o F hD i,
    actualEdgePairing_ne_self Γ hf o F hD i, actualEdgeLabel_contact Γ hf o F hD i,
    actualEdgeLabel_unique Γ hf o F hD i, actualEdgePartner_label Γ hf o F hD i,
    actualEdgePartner_whole_facet Γ hf o F hD i⟩

end WP.Geometry.HyperbolicDirichlet
