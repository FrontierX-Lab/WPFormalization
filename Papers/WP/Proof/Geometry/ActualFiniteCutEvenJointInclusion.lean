import Papers.WP.Proof.Geometry.ActualFiniteCutEvenJointMaps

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
local notation "GQ" => primitiveGeometryOfFiniteCut Δ hf F hs hd z hz
local notation "S" => finiteCutEvenComplete Δ hf F hs hd z hz
local notation "GS" => finiteCutEvenCurves Δ hf F hs hd z hz
local notation "P" => finiteCutEvenIncludePoint Δ hf F hs hd z hz
local notation "I" => finiteCutEvenIncludePrimitive Δ hf F hs hd z hz
local notation "ho" => finiteCutEvenBase Δ F z hz
local notation "hi" => pieceDomain_invariant Δ F z
local notation "hc" => pieceDomain_closed Δ F z
local notation "hconv" => pieceDomain_geodesicallyConvex Δ F z
local notation "hgeo" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz

/-- The empty case uses the SAME point map and SAME E; no second-copy wall is selected. -/
theorem finiteCutEven_empty_joint (hB : B = ∅) :
    C = univ ∧ finiteCutEvenGroup Δ F z hz = Γ ∧ Function.Surjective P := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo z ho
  have hwhole := wallEmptyBoundary Γ C z ho hi hc hconv hgeo hB
  refine ⟨hwhole.1, hwhole.2, ?_⟩
  intro y
  obtain ⟨p, hp⟩ := (wallEmptyEquiv Γ C z ho hi hc hconv hgeo hB).surjective y
  refine ⟨p, ?_⟩
  change wallLeftMap Γ C z ho p = y
  exact (congrFun (wallEmptyEquiv_whole_forward Γ C z ho hi hc hconv hgeo hB) p).symm.trans hp

/-- All actual functional fields are jointly realized on original Q/Geometry9 and canonical E.
The unconstructed finite-cut BorderedGeometry metadata is not assumed or packaged here. -/
theorem actual_finiteCut_even_joint_inclusion :
    PackingClassics S GS ∧
      Function.Injective P ∧
      (∀ p : (Q).Point, ∃ r : ℝ, 0 < r ∧
        WP.External.HyperbolicPacking.IsometryOn P (ball p r)) ∧
      Function.Injective I ∧
      (∀ c : (GQ).Primitive, (GS).length (I c) = (GQ).length c ∧
        (GS).trace (I c) = P '' (GQ).trace c) ∧
      (S).area univ ≤ 2 * (Q).area univ ∧
      (∀ x ∈ C, P ((Q).project x) = (S).project x) ∧
      (B = ∅ → C = univ ∧ finiteCutEvenGroup Δ F z hz = Γ ∧ Function.Surjective P) := by
  have hp := finiteCutEvenIncludePoint_isometry Δ hf F hs hd z hz
  refine ⟨finiteCutEvenPacking Δ hf F hs hd z hz, hp.injective, ?_,
    finiteCutEvenIncludePrimitive_injective Δ hf F hs hd z hz, ?_, ?_,
    finiteCutEvenIncludePoint_project Δ hf F hs hd z hz,
    finiteCutEven_empty_joint Δ hf F hs hd z hz⟩
  · intro p
    exact ⟨1, zero_lt_one, fun x _hx y _hy => hp.dist_eq x y⟩
  · intro c
    exact ⟨finiteCutEvenIncludePrimitive_length Δ hf F hs hd z hz c,
      finiteCutEvenIncludePrimitive_trace Δ hf F hs hd z hz c⟩
  · exact finiteCutEven_area_bound Δ hf F hs hd z hz

end WP.Geometry.HyperbolicModel.FiniteCut
