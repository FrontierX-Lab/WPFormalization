import Papers.WP.Proof.Topology.ActualFiniteCutOriginalCWModel

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.CWCount

open PrimitiveAxisBridge ConvexDomain OriginalBD WP.Topology
open WP.Geometry.HyperbolicGaussBonnet
open WP.External.HyperbolicPacking WP.External.ShortSurfaceEulerGeometry

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Ke" => finiteCutCompactCore Δ F z hz
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "B" => borderedGeometry Δ F z hz hf hs hd
local notation "D" => doublingClassics Δ F z hz hf hs hd
local notation "FCW" => finiteSurfaceCWModel Δ F z hz hf hs hd
local notation "N" => nativeCoreCWData Δ F z hz hf hs hd
local notation "A" => relativeFiniteCutTruncatedDomain Δ F z hz hf (NativeCoreCWData.depth N)
local notation "q0" => relativeTruncatedToOriginalCore Δ F z hz hf hs hd
  (NativeCoreCWData.depth N) (NativeCoreCWData.depth_pos N) (NativeCoreCWData.depth_le N)
local notation "arc0" => mixedBoundaryArc (NativeCoreCWData.halfplanes N)
  (klein (finiteCutInteriorCoreCenter Δ F z hz hf)) (NativeCoreCWData.center N)
  (NativeCoreCWData.frames N) (NativeCoreCWData.shifts N) (NativeCoreCWData.depth N)
  (NativeCoreCWData.shifts_ne N) (NativeCoreCWData.depth_pos N) (NativeCoreCWData.inDisk N)
local notation "Q0" => WP.Topology.FiniteActualArcs.projectArc A arc0
  (NativeCoreCWData.arcs_mem N) q0

/-- The actual original projected vertices are unchanged in the selected F. -/
theorem finiteSurfaceCWModel_vertex_original (v : range (fun a => Q0 a 0)) :
    (FCW).cw.map 0 ((N).vertex ((N).vertexBoundary v)) ![] = v.val :=
  ((N).vertex_inclusion ((N).vertexBoundary v) ![]).trans ((N).vertexValues v)

/-- The actual original projectArc values, at every edge parameter, are unchanged. -/
theorem finiteSurfaceCWModel_edge_original
    (e : range (fun a => Q0 a '' Ioo (0 : unitInterval) 1)) (t : unitInterval) :
    (FCW).cw.map 1 ((N).edge ((N).edgeBoundary e)) ![2 * (t : ℝ) - 1] =
      Q0 e.property.choose t :=
  ((N).edge_inclusion ((N).edgeBoundary e) _).trans ((N).edgeValues e t)

/-- The already geometric B and the OLD genuine three-term Euler have the same normalization. -/
theorem oldChi_eq_negativeEuler :
    finiteCutBettiEuler Δ hf F hs hd z hz = -((B).negativeEuler : ℤ) := by
  have hχ := borderedGeometry_oldChi Δ F z hz hf hs hd
  have he : ((B).negativeEuler : ℤ) + 2 =
      2 * ((B).genus : ℤ) + (B).cusps + (B).boundaries := by
    exact_mod_cast (B).euler_eq
  omega

/-- Every original F, not just the selected native one, transports all three actual Betti terms. -/
theorem every_model_euler_eq_oldChi (M : FiniteSurfaceCWModel B) :
    (Nat.card (M.cells 0) : ℤ) - Nat.card (M.cells 1) + Nat.card (M.cells 2) =
      finiteCutBettiEuler Δ hf F hs hd z hz := by
  have he := (RationalClassicalCW.finite_two_dimensional_singular_euler
    M.Carrier M.dimension_two).2.2
  have hh : RationalRelativeDisk.bettiEuler M.Carrier =
      RationalRelativeDisk.bettiEuler (B).surface.Point := by
    unfold RationalRelativeDisk.bettiEuler
    rw [(RationalHomology.homotopyEquivIso M.equivalent 0).toLinearEquiv.finrank_eq,
      (RationalHomology.homotopyEquivIso M.equivalent 1).toLinearEquiv.finrank_eq,
      (RationalHomology.homotopyEquivIso M.equivalent 2).toLinearEquiv.finrank_eq]
  change (Nat.card (RelCWComplex.cell (univ : Set M.Carrier) 0) : ℤ) -
    Nat.card (RelCWComplex.cell (univ : Set M.Carrier) 1) +
    Nat.card (RelCWComplex.cell (univ : Set M.Carrier) 2) = _
  rw [← he, hh]
  exact (oldChi_eq_rawBetti Δ F z hz hf hs hd).symm

/-- The original all-model Euler interface is proved on the SAME proper Q and actual B. -/
theorem surfaceCellularEulerClassics : SurfaceCellularEulerClassics B where
  euler M := (every_model_euler_eq_oldChi Δ F z hz hf hs hd M).trans
    (oldChi_eq_negativeEuler Δ F z hz hf hs hd)

theorem every_model_euler (M : FiniteSurfaceCWModel B) :
    (Nat.card (M.cells 0) : ℤ) - Nat.card (M.cells 1) + Nat.card (M.cells 2) =
      -((B).negativeEuler : ℤ) :=
  (surfaceCellularEulerClassics Δ F z hz hf hs hd).euler M

/-- Literal joint point/core/primitive data, with no new choice of the surface or double. -/
theorem original_joint_data :
    (B).surface = Q ∧
      (B).curves = primitiveGeometryOfFiniteCut Δ hf F hs hd z hz ∧
      (D).complete = finiteCutEvenComplete Δ hf F hs hd z hz ∧
      (D).curves = finiteCutEvenCurves Δ hf F hs hd z hz ∧
      (D).includePoint = finiteCutEvenIncludePoint Δ hf F hs hd z hz ∧
      (D).includePrimitive = finiteCutEvenIncludePrimitive Δ hf F hs hd z hz ∧
      (FCW).Carrier = Ke ∧
      (FCW).equivalent = finiteCutQuotientCoreHomotopyEquiv Δ F z hz hf hs hd ∧
      (∀ x : Ke, (FCW).equivalent x = x.val) ∧
      ∀ L : ℝ, (B).curves.short L = finiteCutShortClasses Δ hf F hs hd z hz L :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- All four original interfaces are now actually constructed together under normal inputs. -/
theorem exists_original_b_d_f_e :
    ∃ B0 : BorderedGeometry.{0, 0}, ∃ D0 : DoublingClassics B0,
      ∃ F0 : FiniteSurfaceCWModel B0, ∃ E0 : SurfaceCellularEulerClassics B0,
        B0 = B ∧ HEq D0 D ∧ HEq F0 FCW ∧
          HEq E0 (surfaceCellularEulerClassics Δ F z hz hf hs hd) :=
  ⟨B, D, FCW, surfaceCellularEulerClassics Δ F z hz hf hs hd,
    rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end WP.Geometry.HyperbolicModel.FiniteCut.CWCount
