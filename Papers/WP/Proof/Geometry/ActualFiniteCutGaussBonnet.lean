import Papers.WP.Proof.Geometry.ActualFiniteCutDoubleEuler

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge WP.External.HyperbolicPacking
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "S" => finiteCutEvenComplete Δ hf F hs hd z hz
local notation "GS" => finiteCutEvenCurves Δ hf F hs hd z hz
local notation "BE" => finiteCutEvenCompleteBorderedGeometry Δ hf F hs hd z hz
local notation "P" => finiteCutEvenIncludePoint Δ hf F hs hd z hz
local notation "χQ" => finiteCutBettiEuler Δ hf F hs hd z hz
local notation "χE" => finiteCutEvenBettiEuler Δ hf F hs hd z hz

/-- Original Q Gauss--Bonnet in its original finite singular Betti Euler, including H₂. -/
theorem finiteCut_gauss_bonnet : ((Q).area univ).toReal = -2 * Real.pi * (χQ : ℝ) := by
  rcases eq_empty_or_nonempty B with hB | hB
  · exact finiteCutEmpty_gauss_bonnet Δ hf F hs hd z hz hB
  · have hg := finiteCut_area_half_even_euler Δ hf F hs hd z hz hB
    have he := congrArg (fun t : ℤ => (t : ℝ))
      (finiteCutEven_double_euler Δ hf F hs hd z hz hB)
    push_cast at he
    rw [he] at hg
    nlinarith

/-- Exact canonical original-Q measure normalization, not a new Euler defined by area. -/
theorem finiteCut_area_betti_euler :
    (Q).area univ = ENNReal.ofReal (-2 * Real.pi * (χQ : ℝ)) := by
  rw [← finiteCut_gauss_bonnet Δ hf F hs hd z hz]
  exact (ENNReal.ofReal_toReal (Q).finite_area).symm

/-- The actual common tuple supplies Q GB, complete canonical E GB, and the correct two branches. -/
theorem actual_finiteCut_gauss_bonnet_joint :
    (BE).surface = S ∧ HEq (BE).curves GS ∧ (BE).boundaries = 0 ∧
      ((finiteCutEvenRetractionMap Δ hf F hs hd z hz).comp
        (finiteCutEvenPointMap Δ hf F hs hd z hz) = ContinuousMap.id (Q).Point) ∧
      (∀ n, Module.Finite ℚ (WP.Topology.RationalHomology.group (Q).Point n)) ∧
      ((Q).area univ).toReal = -2 * Real.pi * (χQ : ℝ) ∧
      (Q).area univ = ENNReal.ofReal (-2 * Real.pi * (χQ : ℝ)) ∧
      ((S).area univ).toReal = -2 * Real.pi * (χE : ℝ) ∧
      (∀ hn : (B).Nonempty, χE = 2 * χQ ∧ (S).area univ = 2 * (Q).area univ ∧
        ∃ i : BoundaryWall C, ∃ e : finiteCutMetricDouble Δ F z hn ≃ᵢ (S).Point,
          (∀ p, e (finiteCutDoubleLeft Δ F z hn p) = P p) ∧
          (∀ p, e (finiteCutDoubleRight Δ F z hn p) =
            wallRightMap Γ C z (finiteCutEvenBase Δ F z hz) i p) ∧
          (∀ x y, e.symm y = x ↔ e x = y)) ∧
      (B = ∅ → χE = χQ ∧ (S).area univ = (Q).area univ ∧
        ∃ e : (Q).Point ≃ᵢ (S).Point, ∀ p, e p = P p) := by
  obtain ⟨hS, hG, hB⟩ := finiteCutEvenCompleteBorderedGeometry_joint Δ hf F hs hd z hz
  refine ⟨hS, hG, hB, finiteCutEvenRetractionMap_comp Δ hf F hs hd z hz,
    finiteCutHomology_finite Δ hf F hs hd z hz,
    finiteCut_gauss_bonnet Δ hf F hs hd z hz, finiteCut_area_betti_euler Δ hf F hs hd z hz,
    finiteCutEvenComplete_gauss_bonnet Δ hf F hs hd z hz, ?_, ?_⟩
  · intro hn
    exact ⟨finiteCutEven_double_euler Δ hf F hs hd z hz hn,
      finiteCutEven_area_nonempty Δ hf F hs hd z hz hn,
      exists_actual_finiteCut_canonical_double_triangles Δ hf F hs hd z hz hn⟩
  · intro he
    exact ⟨(finiteCutEvenEmpty_euler Δ hf F hs hd z hz he).symm,
      finiteCutEven_area_empty Δ hf F hs hd z hz he,
      finiteCutEvenEmptyEquiv Δ hf F hs hd z hz he, fun _ => rfl⟩

end WP.Geometry.HyperbolicModel.FiniteCut
