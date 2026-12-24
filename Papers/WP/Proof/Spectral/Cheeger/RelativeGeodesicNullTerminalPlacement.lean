import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualNullBlockCompression
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalAssembly

/-! The original terminal placement with no retained wall, when every
original contour is null in the actual cut-piece quotient. -/

noncomputable section
set_option autoImplicit false

open Filter Function Metric Set
open scoped ENNReal MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "π" => OrbitSurface.projection Γ
local notation "wall" => finiteCutTrace Δ hf F hs hd z hz

include hf hs hd hz in
/-- A finite original interface consisting entirely of null contours
admits the exact componentwise terminal placement on the original side. -/
theorem finiteCut_terminalPlacement_of_null_interfaces {n : ℕ}
    (D : Set X) (f : Fin n → ClosedLoop X)
    (hCurves : ∀ i, (f i).Simple ∧ smoothClosedLoop Γ C (f i) ∧
      (f i).trace ⊆ relativeInterior Γ C)
    (hDisj : Pairwise fun i j => Disjoint (f i).trace (f j).trace)
    (hFrontier : frontier D = ⋃ i, (f i).trace)
    (hNull : ∀ i, basedClass (closedPieceLoopInOrbit (f i)) = 1) :
    Nonempty (CutTerminalPlacement D f ∅) := by
  classical
  let g (i : Fin n) := closedPieceLoopInOrbit (f i)
  have hgSimple (i : Fin n) : (g i).Simple := by
    intro s hs' t ht heq
    exact (hCurves i).1 hs' ht (Subtype.ext heq)
  have hgInside (i : Fin n) : (g i).trace ⊆ interior (imageDomain Γ C) := by
    rintro _ ⟨t, rfl⟩
    exact (hCurves i).2.2 (mem_range_self t)
  have hgDisj : Pairwise fun i j => Disjoint (g i).trace (g j).trace := by
    intro i j hij
    change Disjoint (range (Subtype.val ∘ (f i).map)) (range (Subtype.val ∘ (f j).map))
    rw [range_comp, range_comp, disjoint_image_iff Subtype.val_injective]
    exact hDisj hij
  obtain ⟨A, M, block, center, radius, chartRadius, hRadius, hChart, hInside, hChartDisj,
    _, hPlacement⟩ := exists_initial_actual_null_block_placement Δ F z hz g hgSimple hgInside hgDisj
  let component (i : Fin n) : M := block ⟨i, hNull i⟩
  choose L hL hDisc using fun i => hPlacement ⟨i, hNull i⟩
  let members (j : M) := {i : Fin n // component i = j}
  let e (j : M) : Fin (Fintype.card (members j)) ≃ members j := (Fintype.equivFin _).symm
  let idx (i : Fin n) : Fin (Fintype.card (members (component i))) :=
    (e (component i)).symm ⟨i, rfl⟩
  have hIdx (i : Fin n) : (e (component i) (idx i)).val = i :=
    congrArg Subtype.val ((e (component i)).apply_symm_apply ⟨i, rfl⟩)
  let u (k : ℕ) : Icc (0 : ℝ) 1 :=
    ⟨((k : ℝ) + 1)⁻¹, inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hUFirst : (u 0).val = 1 := by norm_num [u]
  have hUPos (k : ℕ) : 0 < (u k).val := inv_pos.mpr (by positivity)
  have hUAnti : Antitone (fun k => (u k).val) := by
    intro k l hkl
    have h : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
    exact inv_anti₀ (by positivity) (by linarith)
  have hUZero : Tendsto (fun k => (u k).val) atTop (𝓝 0) := by
    simpa only [u, div_eq_mul_inv, one_mul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let region (j : M) (k : ℕ) :=
    π '' ((↑) ⁻¹' closedBall (center j : ℂ) ((u k).val * radius j) : Set ℍ)
  have hPack (j : M) := exists_actual_null_block_terminal_compression
    (fun i => f (e j i).val) (fun i => (hCurves (e j i).val).2.1) A
    (fun i => L (e j i).val) (fun i => hL (e j i).val)
    (center j) (radius j) (chartRadius j) (hRadius j).1 (hRadius j).2.1 (hRadius j).2.2
    (hChart j) (hInside j) (fun i t => by
      have he : component (e j i).val = j := (e j i).property
      have hh : (A.coverLift (1, (L (e j i).val).map t) : ℂ) ∈
          ball (center (component (e j i).val) : ℂ) (radius (component (e j i).val)) := hDisc _ _
      rw [he] at hh
      exact hh)
    u hUFirst hUPos hUAnti hUZero
  choose B T terminal hClosed hAnti hLimit hFix hDeck hInit hModel hPlaced hMove hIn using hPack
  let trace (i : Fin n) := T (component i) (idx i)
  let endCurve (k : ℕ) (i : Fin n) := terminal (component i) k (idx i)
  have hRegionSub (j : M) (k : ℕ) : region j k ⊆
      π '' ((↑) ⁻¹' ball (center j : ℂ) (chartRadius j) : Set ℍ) := by
    apply image_mono
    intro x hx
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt
      ((mul_le_of_le_one_left (hRadius j).1.le (u k).property.2).trans_lt (hRadius j).2.1))
  have hRegionDisj (k : ℕ) : (univ : Set M).PairwiseDisjoint (fun j => region j k) :=
    fun i _ j _ hij => (hChartDisj hij).mono (hRegionSub i k) (hRegionSub j k)
  have hCenter (j : M) : π (center j) ∈ imageDomain Γ C :=
    interior_subset (hInside j ⟨center j, mem_ball_self ((hRadius j).1.trans (hRadius j).2.1), rfl⟩)
  let limitPoint (j : M) : X := ⟨π (center j), hCenter j⟩
  let points : Set X := range limitPoint
  have hPoints : points.Finite := finite_range _
  have hRegLimit : (⋃ j, ⋂ k, Subtype.val ⁻¹' region j k : Set X) = points := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      have h : x.val ∈ ⋂ k, region j k := mem_iInter.mpr fun k =>
        (mem_iInter.mp hj k : x ∈ Subtype.val ⁻¹' region j k)
      rw [hLimit j] at h
      exact ⟨j, Subtype.ext (mem_singleton_iff.mp h).symm⟩
    · rintro ⟨j, rfl⟩
      have h : (limitPoint j).val ∈ ⋂ k, region j k := by rw [hLimit j]; exact mem_singleton _
      refine mem_iUnion.mpr ⟨j, mem_iInter.mpr fun k => ?_⟩
      exact (mem_iInter.mp h k : (limitPoint j).val ∈ region j k)
  let S : Finset (Classes.Primitive Γ) := ∅
  let W (c : Classes.Primitive Γ) : Set X := fun x => x ∈ wall c
  have hWalls : (⋃ c ∈ S, W c) = (∅ : Set X) := by simp [S]
  have hLimitFull : (⋃ j, ⋂ k, Subtype.val ⁻¹' region j k : Set X) = (⋃ c ∈ S, W c) ∪ points := by
    rw [hWalls, empty_union]
    exact hRegLimit
  have hDeckFull (i : Fin n) (r s : ℝ) : ((1 : Γ) : SL(2, ℝ)) •
      ((1 : SL(2, ℝ)) • (trace i).coordinatePoint r s) =
      (1 : SL(2, ℝ)) • (trace i).coordinatePoint r (s + (trace i).initialCurve.displacement) := by
    simp only [OneMemClass.coe_one, one_smul]
    exact hDeck (component i) (idx i) r s
  have hInitialFull (i : Fin n) (t : unitInterval) : π ((1 : SL(2, ℝ)) •
      (trace i).initialPoint t.val) = ((f i).map t).val := by
    rw [one_smul]
    have he := hInit (component i) (idx i) t
    change (trace i).initialPoint t.val = (L (e (component i) (idx i)).val).map t at he
    rw [he, hIdx]
    exact hL i t
  have hInitialMotionFull (i : Fin n) (t : unitInterval) : A.coverLift
      (1, (1 : SL(2, ℝ)) • (trace i).initialPoint t.val) =
      (1 : SL(2, ℝ)) • (trace i).curvePoint (endCurve 0 i) t.val := by
    simpa only [one_smul] using hPlaced (component i) (idx i) t
  have hLocalFull (k : ℕ) (i : Fin n) (t : unitInterval) :
      (B (component i) k).coverLift (1, (1 : SL(2, ℝ)) • (trace i).curvePoint (endCurve k i) t.val) =
      (1 : SL(2, ℝ)) • (trace i).curvePoint (endCurve (k + 1) i) t.val := by
    simpa only [one_smul] using hMove (component i) k (idx i) t
  have hInFull (k : ℕ) (i : Fin n) (t : unitInterval) : π ((1 : SL(2, ℝ)) •
      (trace i).curvePoint (endCurve k i) t.val) ∈ region (component i) k := by
    simpa only [one_smul] using hIn (component i) k (idx i) t
  exact ⟨hWalls ▸ finiteCut_terminalPlacement_of_selected_walls Δ hf F hs hd z hz D f S points points
    hPoints subset_union_right (by simp [S]) hFrontier A (fun k j => B j k)
    region component hClosed hAnti hRegionDisj (fun k j => hFix j k) hLimitFull hPoints.isClosed
    trace (fun _ => 1) (fun _ => 1) hDeckFull hInitialFull endCurve
    (fun k i => hModel (component i) k (idx i)) hInitialMotionFull hLocalFull hInFull⟩

end WP.Spectral.RelativeGeodesic
