import Papers.WP.Proof.Geometry.ConnectedCutCarrier.Carrier

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Stage1.ConnectedCut
open Set
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ)) (z : ℍ) (hz : z ∈ FiniteCut.cutOpen Γ F)
  (hf : OrbitSurface.area Γ univ ≠ ⊤)
  (hs : ∀ c ∈ F, Set.InjOn
    (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis) (Ico 0 (Classes.length Γ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))

local notation "B" => FiniteCut.OriginalBD.borderedGeometry Γ F z hz hf hs hd
local notation "R" => FiniteCut.IntrinsicBoundary.boundaryRealization Γ F z hz hf hs hd

/-- Actual formal sides inject into the ORIGINAL cut class times two sides;
parallel ambient images stay distinct through the Bool side label. -/
def formalSideEmbedding : Fin (B).boundaries ↪ (F × Bool) :=
  (FiniteCut.IntrinsicBoundary.physicalIndex Γ F z hz hf hs hd).toEmbedding.trans
    (FiniteCut.finiteCutSideEmbedding Γ F hs hd z hz)

theorem formalSideEmbedding_length (j : Fin (B).boundaries) :
    (B).curves.length ((R).curve j) =
      Classes.length Γ ((formalSideEmbedding Γ F z hz hf hs hd j).1.val) :=
  FiniteCut.IntrinsicBoundary.physicalCurve_period Γ F z hz hf hs hd j

/-- The weighted version of the genuine two-side catalogue. This is a
generic finite-cut bound; identifying the surviving RN cycles is needed
to obtain the paper's sharper original 2rL budget. -/
theorem finiteCut_boundaryLength_le_twice_cut_length :
    boundaryLength R ≤ 2 * ∑ c ∈ F, Classes.length Γ c := by
  classical
  let e := formalSideEmbedding Γ F z hz hf hs hd
  let w : F × Bool → ℝ := fun a => Classes.length Γ a.1.val
  have hw (a : F × Bool) : 0 ≤ w a := (Classes.length_pos Γ a.1.val).le
  calc
    boundaryLength R = ∑ j : Fin (B).boundaries, w (e j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact formalSideEmbedding_length Γ F z hz hf hs hd j
    _ = ∑ a ∈ Finset.univ.image e, w a := by
      symm
      exact Finset.sum_image (fun _ _ _ _ he => e.injective he)
    _ ≤ ∑ a : F × Bool, w a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hw a)
    _ = 2 * ∑ c ∈ F, Classes.length Γ c := by
      dsimp only [w]
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ← two_mul]
      rw [← Finset.mul_sum, Finset.sum_coe_sort]

end WP.V5.Stage1.ConnectedCut
