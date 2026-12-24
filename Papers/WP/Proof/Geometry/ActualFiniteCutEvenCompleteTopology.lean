import Papers.WP.Proof.Topology.ActualFiniteCutSplitHomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge WP.External.HyperbolicPacking WP.Topology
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
local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "χQ" => finiteCutBettiEuler Δ hf F hs hd z hz
local notation "χE" => finiteCutEvenBettiEuler Δ hf F hs hd z hz

/-- The actual complete E geometry. This does not construct a proper finite-cut Q geometry. -/
def finiteCutEvenCompleteBorderedGeometry : BorderedGeometry.{0, 0} := by
  letI := finiteCutEven_discrete Δ F hs hd z hz
  letI := finiteCutEven_free Δ F hs hd z hz
  exact CompleteFiniteType.completeBorderedGeometry E
    (finiteCutEven_finite_area Δ hf F hs hd z hz)

local notation "BE" => finiteCutEvenCompleteBorderedGeometry Δ hf F hs hd z hz

/-- All original complete-B data use exactly the already constructed S and GS. -/
theorem finiteCutEvenCompleteBorderedGeometry_joint :
    (BE).surface = S ∧ HEq (BE).curves GS ∧ (BE).boundaries = 0 := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  exact ⟨rfl, HEq.rfl, CompleteFiniteType.physicalBoundaryNumber_zero E⟩

/-- Genuine complete-E standard type, with geometric genus and actual parabolic cusp count. -/
def finiteCutEvenCompleteFiniteType :
    (S).Point ≃ₜ CompleteFiniteType.finiteTypeModel (BE).genus (BE).cusps := by
  letI := finiteCutEven_discrete Δ F hs hd z hz
  letI := finiteCutEven_free Δ F hs hd z hz
  exact CompleteFiniteType.completeBorderedGeometry_finiteTypeHomeomorph E
    (finiteCutEven_finite_area Δ hf F hs hd z hz)

/-- The concrete accepted same-depth complete-E core CW model, with its actual maps. -/
def finiteCutEvenCompleteCWModel :
    WP.External.ShortSurfaceEulerGeometry.FiniteSurfaceCWModel BE := by
  letI := finiteCutEven_discrete Δ F hs hd z hz
  letI := finiteCutEven_free Δ F hs hd z hz
  exact CompleteFiniteType.completeFiniteSurfaceCWModel E
    (finiteCutEven_finite_area Δ hf F hs hd z hz)

/-- The complete geometry's genuine genus/cusp formula is the actual Betti Euler. -/
theorem finiteCutEvenComplete_euler :
    χE = (2 : ℤ) - 2 * (BE).genus - (BE).cusps := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  exact CompleteFiniteType.completeBorderedGeometry_euler E
    (finiteCutEven_finite_area Δ hf F hs hd z hz)

/-- Canonical complete-E Gauss--Bonnet, with the actual E Betti Euler and canonical measure. -/
theorem finiteCutEvenComplete_gauss_bonnet : ((S).area univ).toReal =
    -2 * Real.pi * (χE : ℝ) := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  exact RationalActualCoreEuler.toReal_area_euler E
    (finiteCutEven_finite_area Δ hf F hs hd z hz)

/-- The original exact two-copy area has the original nonempty-boundary hypothesis. -/
theorem finiteCutEven_area_nonempty (hB : (B).Nonempty) :
    (S).area univ = 2 * (Q).area univ := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  obtain ⟨ho, hh⟩ := exists_actual_finiteCut_even_area Δ hf F hs hd z hz
  exact hh.2.2.1 hB

/-- A HALF relation to χE only. This is not Gauss--Bonnet in terms of χQ. -/
theorem finiteCut_area_half_even_euler (hB : (B).Nonempty) :
    ((Q).area univ).toReal = -Real.pi * (χE : ℝ) := by
  have ha := congrArg ENNReal.toReal (finiteCutEven_area_nonempty Δ hf F hs hd z hz hB)
  rw [ENNReal.toReal_mul] at ha
  norm_num only [ENNReal.toReal_ofNat] at ha
  have hg := finiteCutEvenComplete_gauss_bonnet Δ hf F hs hd z hz
  linarith

/-- In the empty case there is exactly one copy and the same canonical total area. -/
theorem finiteCutEven_area_empty (hB : B = ∅) : (S).area univ = (Q).area univ := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  obtain ⟨ho, hh⟩ := exists_actual_finiteCut_even_area Δ hf F hs hd z hz
  exact (hh.2.2.2 hB).2

/-- Empty boundary identifies the actual Q and E Betti Eulers and hence genuine Q GB. -/
theorem finiteCutEmpty_gauss_bonnet (hB : B = ∅) :
    ((Q).area univ).toReal = -2 * Real.pi * (χQ : ℝ) := by
  rw [← finiteCutEven_area_empty Δ hf F hs hd z hz hB,
    finiteCutEvenEmpty_euler Δ hf F hs hd z hz hB]
  exact finiteCutEvenComplete_gauss_bonnet Δ hf F hs hd z hz

/-- The empty original Q has the genuine standard homeotype, by the same whole point map. -/
def finiteCutEmptyFiniteType (hB : B = ∅) :
    (Q).Point ≃ₜ CompleteFiniteType.finiteTypeModel (BE).genus (BE).cusps :=
  (finiteCutEvenEmptyEquiv Δ hf F hs hd z hz hB).toHomeomorph.trans
    (finiteCutEvenCompleteFiniteType Δ hf F hs hd z hz)

/-- Joint actual complete geometry and original-Q topology,
without any proper-B/D or double-Euler input. -/
theorem actual_finiteCut_even_complete_topology :
    (BE).surface = S ∧ HEq (BE).curves GS ∧ (BE).boundaries = 0 ∧
      ((finiteCutEvenRetractionMap Δ hf F hs hd z hz).comp
        (finiteCutEvenPointMap Δ hf F hs hd z hz) = ContinuousMap.id (Q).Point) ∧
      (∀ n, Module.Finite ℚ (RationalHomology.group (Q).Point n)) ∧
      (∀ n, CategoryTheory.Limits.IsZero (RationalHomology.group (Q).Point (n + 3))) ∧
      ((S).area univ).toReal = -2 * Real.pi * (χE : ℝ) := by
  obtain ⟨hS, hG, hB⟩ := finiteCutEvenCompleteBorderedGeometry_joint Δ hf F hs hd z hz
  exact ⟨hS, hG, hB, finiteCutEvenRetractionMap_comp Δ hf F hs hd z hz,
    finiteCutHomology_finite Δ hf F hs hd z hz,
    finiteCutHomology_higher_isZero Δ hf F hs hd z hz,
    finiteCutEvenComplete_gauss_bonnet Δ hf F hs hd z hz⟩

end WP.Geometry.HyperbolicModel.FiniteCut
