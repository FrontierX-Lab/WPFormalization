import Papers.WP.Proof.Geometry.ActualFiniteCutOriginalBordered

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.OriginalBD

open PrimitiveAxisBridge ConvexDomain WP.Topology WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicCusps CuspPush PhysicalCuspLabels
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "GQ" => primitiveGeometryOfFiniteCut Δ hf F hs hd z hz
local notation "S" => finiteCutEvenComplete Δ hf F hs hd z hz
local notation "GS" => finiteCutEvenCurves Δ hf F hs hd z hz
local notation "P" => finiteCutEvenIncludePoint Δ hf F hs hd z hz
local notation "I" => finiteCutEvenIncludePrimitive Δ hf F hs hd z hz
local notation "B" => borderedGeometry Δ F z hz hf hs hd

/-- Every original D field uses exactly the already proved SAME canonical S/GS/P/I. -/
def doublingClassics : DoublingClassics B where
  complete := S
  curves := GS
  packing := finiteCutEvenPacking Δ hf F hs hd z hz
  includePoint := P
  point_injective := (finiteCutEvenIncludePoint_isometry Δ hf F hs hd z hz).injective
  local_isometry := (actual_finiteCut_even_joint_inclusion Δ hf F hs hd z hz).2.2.1
  includePrimitive := I
  primitive_injective := finiteCutEvenIncludePrimitive_injective Δ hf F hs hd z hz
  length_preserved := finiteCutEvenIncludePrimitive_length Δ hf F hs hd z hz
  trace_preserved := finiteCutEvenIncludePrimitive_trace Δ hf F hs hd z hz
  area_double := finiteCutEven_area_bound Δ hf F hs hd z hz

theorem doublingClassics_fields :
    (doublingClassics Δ F z hz hf hs hd).complete = S ∧
      (doublingClassics Δ F z hz hf hs hd).curves = GS ∧
      (doublingClassics Δ F z hz hf hs hd).includePoint = P ∧
      (doublingClassics Δ F z hz hf hs hd).includePrimitive = I :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The complete original trace, rather than a chosen point or one containment, commutes. -/
theorem doublingClassics_project_and_trace :
    (∀ x ∈ C, (doublingClassics Δ F z hz hf hs hd).includePoint ((Q).project x) =
      (doublingClassics Δ F z hz hf hs hd).complete.project x) ∧
    ∀ γ : (B).curves.Primitive,
      (doublingClassics Δ F z hz hf hs hd).curves.trace
          ((doublingClassics Δ F z hz hf hs hd).includePrimitive γ) =
        (doublingClassics Δ F z hz hf hs hd).includePoint '' (B).curves.trace γ :=
  ⟨finiteCutEvenIncludePoint_project Δ hf F hs hd z hz,
    finiteCutEvenIncludePrimitive_trace Δ hf F hs hd z hz⟩

/-- Empty physical boundary retains the SAME single-copy group and SAME point inclusion. -/
theorem doublingClassics_empty (hB : boundary Γ C = ∅) :
    C = univ ∧ finiteCutEvenGroup Δ F z hz = Γ ∧
      ∃ e : (B).surface.Point ≃ᵢ (doublingClassics Δ F z hz hf hs hd).complete.Point,
        ⇑e = (doublingClassics Δ F z hz hf hs hd).includePoint ∧
        (doublingClassics Δ F z hz hf hs hd).complete.area univ = (B).surface.area univ ∧
        finiteCutEvenBettiEuler Δ hf F hs hd z hz = finiteCutBettiEuler Δ hf F hs hd z hz := by
  have h := finiteCutEven_empty_joint Δ hf F hs hd z hz hB
  exact ⟨h.1, h.2.1, finiteCutEvenEmptyEquiv Δ hf F hs hd z hz hB, rfl,
    finiteCutEven_area_empty Δ hf F hs hd z hz hB,
    (finiteCutEvenEmpty_euler Δ hf F hs hd z hz hB).symm⟩

/-- The nonempty branch is the original canonical metric double with its actual point triangles. -/
theorem doublingClassics_nonempty (hB : (boundary Γ C).Nonempty) :
    finiteCutEvenBettiEuler Δ hf F hs hd z hz = 2 * finiteCutBettiEuler Δ hf F hs hd z hz ∧
      (doublingClassics Δ F z hz hf hs hd).complete.area univ = 2 * (B).surface.area univ ∧
      ∃ i : BoundaryWall C,
      ∃ e : finiteCutMetricDouble Δ F z hB ≃ᵢ (doublingClassics Δ F z hz hf hs hd).complete.Point,
        (∀ p, e (finiteCutDoubleLeft Δ F z hB p) =
          (doublingClassics Δ F z hz hf hs hd).includePoint p) ∧
        (∀ p, e (finiteCutDoubleRight Δ F z hB p) =
          wallRightMap Γ C z (finiteCutEvenBase Δ F z hz) i p) ∧
        ∀ x y, e.symm y = x ↔ e x = y := by
  exact ⟨finiteCutEven_double_euler Δ hf F hs hd z hz hB,
    finiteCutEven_area_nonempty Δ hf F hs hd z hz hB,
    exists_actual_finiteCut_canonical_double_triangles Δ hf F hs hd z hz hB⟩

/-- The original B and its actual original D exist together under only normal finite-cut inputs. -/
theorem exists_original_b_d :
    ∃ B0 : BorderedGeometry.{0, 0}, ∃ D0 : DoublingClassics B0,
      B0 = B ∧ HEq D0 (doublingClassics Δ F z hz hf hs hd) :=
  ⟨B, doublingClassics Δ F z hz hf hs hd, rfl, HEq.rfl⟩

end WP.Geometry.HyperbolicModel.FiniteCut.OriginalBD
