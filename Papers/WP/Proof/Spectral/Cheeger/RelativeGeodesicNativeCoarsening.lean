import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoarsenSides
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicConnectedRealization

/-! Coarsen the physical geodesic partition on its original bordered piece. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal MatrixGroups UpperHalfPlane
open WP.External
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "Y" => Space Γ C
local notation "μ" => canonicalArea Γ C
local notation "traceY" => finiteCutTrace Δ hf F hs hd z hz

/-- Coarsen the actual original geodesic partition by filling same-color
walls. The new sides are connected and their common physical frontier
uses exactly the crossing geodesics, with the prescribed smaller mass. -/
theorem finiteGeodesicPartition_coarsen {D : Set Y}
    (P : FiniteGeodesicPartition Δ hf F hs hd z hz D)
    {n r : ℕ} (G : MulticurveCutData n r) (edge : Fin r ≃ P.family)
    (R : CollaredRegions Y G) (hWall : ∀ e, R.wall e = traceY (edge e).val)
    (U : Finset (Fin G.components))
    (hU : G.ConnectedWithin U) (hUc : G.ConnectedWithin (Finset.univ \ U))
    (hHalf : vertexMass G (fun j => (μ).real (R.region j)) U ≤ (μ).real univ / 2) :
    ∃ A : Set Y, ∃ Q : FiniteGeodesicPartition Δ hf F hs hd z hz A,
      IsConnected A ∧ IsConnected (interior Aᶜ) ∧
      (Q.family : Set (Classes.Primitive Γ)) =
        (fun e => (edge e).val) '' (G.crossingEdges U : Set (Fin r)) ∧
      smallerSideArea Γ C A = vertexMass G (fun j => (μ).real (R.region j)) U := by
  classical
  let A := R.side U
  let family := (G.crossingEdges U).image (fun e => (edge e).val)
  have hSub : family ⊆ P.family := by
    intro c hc
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hc
    exact (edge e).property
  have hFront : frontier A = ⋃ c ∈ family, traceY c := by
    rw [show frontier A = R.crossingCarrier U from R.frontier_side U]
    ext x
    constructor
    · intro hx
      obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨(edge e).val, Finset.mem_image.mpr ⟨e, he, rfl⟩,
        hWall e ▸ hx⟩
    · intro hx
      obtain ⟨c, hc, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hc
      exact mem_iUnion₂.mpr ⟨e, he, (hWall e).symm ▸ hx⟩
  let Q : FiniteGeodesicPartition Δ hf F hs hd z hz A :=
    ⟨family, fun c hc => P.simple c (hSub hc),
      fun c hc d hd' hne => P.disjoint c (hSub hc) d (hSub hd') hne,
      fun c hc => P.internal c (hSub hc), R.isOpen_side U, R.regularOpen_side U, hFront⟩
  refine ⟨A, Q, R.isConnected_side U hU, ?_, Finset.coe_image, ?_⟩
  · change IsConnected (interior (R.side U)ᶜ)
    rw [R.interior_complement_side]
    exact R.isConnected_side _ hUc
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr
    (finiteCutQuotientSurface Δ hf F hs hd z hz).finite_area⟩
  have hNull (e : Fin r) : μ (R.wall e) = 0 := by
    apply measure_mono_null _ (finiteGeodesicPartition_frontier_area_zero Δ hf F hs hd z hz P)
    rw [hWall e, P.frontier_eq]
    exact subset_iUnion₂_of_subset (edge e).val (edge e).property Subset.rfl
  have hMass : (μ).real A = vertexMass G (fun j => (μ).real (R.region j)) U :=
    R.measureReal_side μ U hNull
  have hLe : (μ).real A ≤ (μ).real univ - (μ).real A := by
    rw [← hMass] at hHalf
    linarith
  rw [smallerSideArea, min_eq_left hLe, hMass]

end WP.Spectral.RelativeGeodesic
