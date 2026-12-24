import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCornerChart

/-! Actual upstairs signed equations for the rounded frontier. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Filter Metric _root_.Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)

/-- An open sheet over a frontier point gives an actual smooth signed
defining function. The sign and zero readouts use the original quotient and
the same physical side. -/
def PhysicalSignedFrontierNeighborhood (A : Set (Space Γ C)) (x : Space Γ C) : Prop :=
  ∃ (U : Set ℍ) (z : ℍ) (f : ℂ → ℝ),
    IsOpen U ∧ U ⊆ interior C ∧ z ∈ U ∧ OrbitSurface.projection Γ z = x.val ∧
    InjOn (OrbitSurface.projection Γ) U ∧
    ∀ w ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) f (w : ℂ) ∧
      (0 < f (w : ℂ) ↔ OrbitSurface.projection Γ w ∈ Subtype.val '' A) ∧
      (f (w : ℂ) = 0 ↔ OrbitSurface.projection Γ w ∈ Subtype.val '' frontier A) ∧
      (f (w : ℂ) = 0 → fderiv ℝ f (w : ℂ) ≠ 0)

/-- Sets agreeing throughout an open neighborhood have the same frontier
there. This is a local statement about the original topological frontier. -/
theorem frontier_eqOn_of_eqOn_open {T : Type*} [TopologicalSpace T]
    {A B W : Set T} (hW : IsOpen W) (hEq : ∀ y ∈ W, y ∈ A ↔ y ∈ B) :
    ∀ y ∈ W, y ∈ frontier A ↔ y ∈ frontier B := by
  let f : W → T := Subtype.val
  have hf : IsOpenEmbedding f := hW.isOpenEmbedding_subtypeVal
  have hSets : f ⁻¹' A = f ⁻¹' B := Set.ext fun y => hEq y.val y.property
  have hFront : f ⁻¹' frontier A = f ⁻¹' frontier B := by
    rw [hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous,
      hf.isOpenMap.preimage_frontier_eq_frontier_preimage hf.continuous, hSets]
  intro y hy
  change (⟨y, hy⟩ : W) ∈ f ⁻¹' frontier A ↔ ⟨y, hy⟩ ∈ f ⁻¹' frontier B
  rw [hFront]

/-- A genuine upstairs signed equation transfers to another side with
which the original agrees near the point. The sheet is shrunk by an
actual quotient neighborhood. -/
theorem PhysicalSignedFrontierNeighborhood.congr_near
    {A B : Set (Space Γ C)} {x : Space Γ C}
    (h : PhysicalSignedFrontierNeighborhood Γ C A x)
    (hSame : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ B) :
    PhysicalSignedFrontierNeighborhood Γ C B x := by
  obtain ⟨W, hWSub, hW, hxW⟩ := _root_.mem_nhds_iff.mp hSame
  have hSides (y : Space Γ C) (hy : y ∈ W) : y ∈ A ↔ y ∈ B := hWSub hy
  have hFront := frontier_eqOn_of_eqOn_open hW hSides
  obtain ⟨O, hO, hOW⟩ := (isOpen_induced_iff (f := (Subtype.val : Space Γ C → OrbitSurface Γ))).mp hW
  obtain ⟨U, z, f, hU, hInside, hz, hProj, hInj, hData⟩ := h
  let U' := U ∩ OrbitSurface.projection Γ ⁻¹' O
  have hU' : IsOpen U' := hU.inter (hO.preimage (OrbitSurface.continuous_projection Γ))
  have hxO : x.val ∈ O := by
    change x ∈ Subtype.val ⁻¹' O
    rwa [hOW]
  have hz' : z ∈ U' := by
    refine ⟨hz, ?_⟩
    change OrbitSurface.projection Γ z ∈ O
    rwa [hProj]
  refine ⟨U', z, f, hU', inter_subset_left.trans hInside, hz', hProj,
    hInj.mono inter_subset_left, ?_⟩
  intro w hw
  let y : Space Γ C := ⟨OrbitSurface.projection Γ w,
    ⟨w, interior_subset (hInside hw.1), rfl⟩⟩
  have hyW : y ∈ W := by
    rw [← hOW]
    exact hw.2
  have hRead (S : Set (Space Γ C)) :
      OrbitSurface.projection Γ w ∈ Subtype.val '' S ↔ y ∈ S := by
    constructor
    · rintro ⟨a, ha, he⟩
      exact Subtype.ext (show a.val = y.val from he) ▸ ha
    · intro hy
      exact ⟨y, hy, rfl⟩
  obtain ⟨hf, hSign, hZero, hD⟩ := hData w hw.1
  exact ⟨hf, hSign.trans ((hRead A).trans ((hSides y hyW).trans (hRead B).symm)),
    hZero.trans ((hRead (frontier A)).trans ((hFront y hyW).trans (hRead (frontier B)).symm)),
    hD⟩

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ)

local notation "Gpiece" => pieceGroup Δ F z
local notation "Y" => pieceDomain Δ F z
local notation "X" => Space Gpiece Y

/-- Every point in a certified physical rounding chart has a genuine
upstairs signed equation for that same rounded side. This also includes
points of its graph away from the portion that was changed. -/
theorem smoothPhysicalCornerChart_rounded_side_signed_neighborhood
    {A : Set X} {x : X} (chart : ℝ × ℝ → X)
    (hChart : IsOpenEmbedding chart) (hInside : range chart ⊆ relativeInterior Gpiece Y)
    (hSmooth : SmoothPhysicalCornerChart Δ F z chart)
    (ε : ℝ) (above : Bool)
    (hSide : chart ⁻¹' A = cornerSide above (roundedCorner ε))
    (hx : x ∈ range chart) :
    PhysicalSignedFrontierNeighborhood Gpiece Y A x := by
  obtain ⟨up, hUp, hDiff, hProj, inv, hInv⟩ := hSmooth
  obtain ⟨q₀, rfl⟩ := hx
  let U := range up
  let v (w : ℂ) := (inv w).2 - roundedCorner ε (inv w).1
  let σ : ℝ := if above then 1 else -1
  let f (w : ℂ) := σ * v w
  have hσ : σ ≠ 0 := by dsimp [σ]; split <;> norm_num
  have hv (q : ℝ × ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) v (up q : ℂ) ∧
      fderiv ℝ v (up q : ℂ) ≠ 0 ∧ v (up q : ℂ) = q.2 - roundedCorner ε q.1 :=
    roundedCorner_regular_level_in_smooth_coordinates
      (F := fun w => (up w : ℂ)) (G := inv) ε
      (hDiff.differentiable (by simp) q) (hInv q).2 (Eventually.of_forall fun p => (hInv p).1)
  have hRead (D : Set X) (q : ℝ × ℝ) :
      OrbitSurface.projection Gpiece (up q) ∈ Subtype.val '' D ↔ chart q ∈ D := by
    rw [← hProj q]
    constructor
    · rintro ⟨y, hy, he⟩
      exact Subtype.ext he ▸ hy
    · exact fun h => mem_image_of_mem _ h
  have hFront : chart ⁻¹' frontier A = {p | p.2 = roundedCorner ε p.1} := by
    rw [hChart.isOpenMap.preimage_frontier_eq_frontier_preimage hChart.continuous, hSide,
      cornerSide_frontier_eq_graph (roundedCorner_contDiff ε).continuous]
  have hInjective : InjOn (OrbitSurface.projection Gpiece) U := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ he
    exact congrArg up (hChart.injective (Subtype.ext ((hProj p).trans (he.trans (hProj q).symm))))
  refine ⟨U, up q₀, f, hUp.isOpen_range, ?_, mem_range_self q₀, (hProj q₀).symm,
    hInjective, ?_⟩
  · rintro _ ⟨q, rfl⟩
    rw [← preimage_interior Gpiece Y (pieceDomain_invariant Δ F z)]
    change OrbitSurface.projection Gpiece (up q) ∈ interior (imageDomain Gpiece Y)
    rw [← hProj q]
    exact hInside (mem_range_self q)
  · rintro _ ⟨q, rfl⟩
    have hValue : v (up q : ℂ) = q.2 - roundedCorner ε q.1 := (hv q).2.2
    have hSideq : chart q ∈ A ↔ q ∈ cornerSide above (roundedCorner ε) := by
      change q ∈ chart ⁻¹' A ↔ _
      rw [hSide]
    have hFrontq : chart q ∈ frontier A ↔ q.2 = roundedCorner ε q.1 := by
      change q ∈ chart ⁻¹' frontier A ↔ _
      rw [hFront]
      rfl
    refine ⟨contDiffAt_const.mul (hv q).1, ?_, ?_, ?_⟩
    · rw [hRead A q, hSideq]
      change 0 < σ * v (up q : ℂ) ↔ _
      rw [hValue]
      cases above <;> simp [σ, cornerSide, sub_neg, sub_pos]
    · rw [hRead (frontier A) q, hFrontq]
      change σ * v (up q : ℂ) = 0 ↔ _
      rw [mul_eq_zero, or_iff_right hσ, hValue, sub_eq_zero]
    · intro _
      have hDF : fderiv ℝ f (up q : ℂ) = σ • fderiv ℝ v (up q : ℂ) := by
        exact (((hv q).1.differentiableAt (by simp)).hasFDerivAt.const_smul σ).fderiv
      rw [hDF]
      exact smul_ne_zero hσ (hv q).2.1

end WP.Spectral.RelativeGeodesic
