import Papers.WP.Proof.Topology.RationalSingleDiskSingularEuler
import Papers.WP.Proof.Geometry.ActualCoreOneSkeletonSingularEuler
import Papers.WP.Proof.Geometry.ActualCoreAtDepth
import Papers.WP.Proof.Geometry.ActualCoreAbsoluteCW
import Papers.WP.Proof.Geometry.ActualPolygonCountArea

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric CategoryTheory _root_.Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.RetainedSides WP.Geometry.HyperbolicDirichlet

namespace WP.Topology.RationalActualCoreEuler

section ActualMaps
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤) (δ : ℝ) (hδ : 0 < δ) (hquarter : δ < 1 / 4)

/-- The same original homology isomorphism expression, without loading a duplicate private
geometric owner beside the accepted canonical actual depth deformation. -/
def coreHomologyIso (n : ℕ) : RationalHomology.group (OrbitSurface Γ) n ≅
    RationalHomology.group (deepParabolicTruncation Γ δ) n :=
  RationalHomology.homotopyEquivIso (actualCoreHomotopyEquivAtDepth Γ hf δ hδ hquarter) n

@[simp] theorem coreHomologyIso_hom (n : ℕ) : (coreHomologyIso Γ hf δ hδ hquarter n).hom =
    RationalHomology.map (actualCoreRetractionAtDepth Γ hf δ hδ hquarter) n := rfl

@[simp] theorem coreHomologyIso_inv (n : ℕ) : (coreHomologyIso Γ hf δ hδ hquarter n).inv =
    RationalHomology.map (actualCoreInclusionAtDepth Γ δ) n := rfl

include hf hδ hquarter in
theorem finrank_coreHomologyIso (n : ℕ) :
    Module.finrank ℚ (RationalHomology.group (OrbitSurface Γ) n) =
      Module.finrank ℚ (RationalHomology.group (deepParabolicTruncation Γ δ) n) :=
  (coreHomologyIso Γ hf δ hδ hquarter n).toLinearEquiv.finrank_eq
end ActualMaps

section Configuration
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
variable (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ) (hf : OrbitSurface.area Γ univ ≠ ⊤)
variable (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
  actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ)
variable (havoid : ∀ i : ActualIdealIndex Γ o F hD,
  Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
    (actualIdealForbidden Γ o F hD i))
variable (hdisj : Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
  (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
  (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))
variable (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
  ⋃ i : ActualIdealIndex Γ o F hD,
    {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})




variable (γ : ActualIdealIndex Γ o F hD → Γ)
variable (hprim : ∀ i, γ i ∈ primitiveParabolics Γ)
variable (hform : ∀ i, WP.Geometry.HyperbolicMargulis.inFrame (P i) (γ i) =
  WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent (q i) ∨
  WP.Geometry.HyperbolicMargulis.inFrame (P i) (γ i) =
    -WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent (q i))
variable (hδe : δ < 1 / 8)



/-- The actual characteristic map is constructed at this same original configuration. -/
def attachment : RationalSingleDisk.Attachment (deepParabolicTruncation Γ δ)
    (actualCoreBoundaryImage Γ o δ) := Classical.choice (show Nonempty
      (RationalSingleDisk.Attachment (deepParabolicTruncation Γ δ)
        (actualCoreBoundaryImage Γ o δ)) from by
  obtain ⟨χ, hc, hb, hs, hcover, _⟩ := exists_actualCoreAbsoluteCW_at_configuration
    Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ hprim hform hδe
  exact ⟨⟨χ, hc, hb, hs, hcover⟩⟩)

local instance : TopologicalSpace (ActualCoreEdgeIndex Γ o F hD hf) := ⊥
local instance : DiscreteTopology (ActualCoreEdgeIndex Γ o F hD hf) := ⟨rfl⟩

include P q hq hδ hf hpole hhigh havoid hdisj hcut γ hprim hform hδe

/-- Genuine finite singular homology in every degree on this same actual core. -/
theorem core_finite (n : ℕ) : Module.Finite ℚ
    (RationalHomology.group (deepParabolicTruncation Γ δ) n) := by
  exact RationalSingleDisk.total_finite
    (RationalActualCoreGraph.nativeGraphData Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe)
    (attachment Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ hprim hform hδe) n

/-- Higher vanishing starts above degree two: the closed-surface H2 is retained. -/
theorem core_higher_isZero (n : ℕ) : CategoryTheory.Limits.IsZero
    (RationalHomology.group (deepParabolicTruncation Γ δ) (n + 3)) := by
  exact RationalSingleDisk.total_higher_isZero
    (RationalActualCoreGraph.nativeGraphData Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe)
    (attachment Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ hprim hform hδe) n

/-- This is a true homological alternating sum after all-degree finiteness was proved. -/
def coreEuler : ℤ := RationalSingleDisk.singularEuler
  (RationalActualCoreGraph.nativeGraphData Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
    γ hprim hform hδe)
  (attachment Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ hprim hform hδe)

theorem core_euler_counts : coreEuler Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
    γ hprim hform hδe = (actualFiniteVertexCycleCount Γ hf o F hD : ℤ) -
      actualUnorientedEdgeCount Γ hf o F hD + 1 := by
  rw [coreEuler, RationalSingleDisk.euler_identity]
  have he := RationalActualCoreGraph.euler_identity Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut γ hprim hform hδe
  exact congrArg (· + 1) he

end Configuration

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)

/-- A common small-depth configuration supplies finite homology and the same original counts. -/
theorem exists_core_betti_counts (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) :
    ∃ δ : ℝ, ∃ _hδ : 0 < δ, δ < 1 / 8 ∧
      (∀ n : ℕ, Module.Finite ℚ (RationalHomology.group (deepParabolicTruncation Γ δ) n)) ∧
      (∀ n : ℕ, CategoryTheory.Limits.IsZero
        (RationalHomology.group (deepParabolicTruncation Γ δ) (n + 3))) ∧
      (Module.finrank ℚ (RationalHomology.group (deepParabolicTruncation Γ δ) 0) : ℤ) -
        Module.finrank ℚ (RationalHomology.group (deepParabolicTruncation Γ δ) 1) +
        Module.finrank ℚ (RationalHomology.group (deepParabolicTruncation Γ δ) 2) =
          (actualFiniteVertexCycleCount Γ hf o F hD : ℤ) -
            actualUnorientedEdgeCount Γ hf o F hD + 1 := by
  obtain ⟨γ, P, q, δ, hδ, hq, hpole, _hδB, hδe, hγ, hcut, hhigh, havoid, hdisj, _, _⟩ :=
    exists_actual_retained_side_arcs Γ o F hD hf ho 1 zero_lt_one
  have hprim (i) := ((mem_finiteMeetingPrimitiveLifts Γ hf o ho (γ i)).mp (hγ i).1).1
  have hform (i) := (hγ i).2
  refine ⟨δ, hδ, hδe, ?_, ?_, ?_⟩
  · exact core_finite Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ hprim hform hδe
  · exact core_higher_isZero Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
      γ hprim hform hδe
  · exact core_euler_counts Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ hprim hform hδe

include hf

/-- Actual retraction/inclusion homology maps transport finiteness to the original orbit surface. -/
theorem orbit_finite (n : ℕ) : Module.Finite ℚ (RationalHomology.group (OrbitSurface Γ) n) := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  obtain ⟨δ, hδ, hδe, hfinite, _, _⟩ := exists_core_betti_counts Γ hf o F hD ho
  let := hfinite n
  exact (coreHomologyIso Γ hf δ hδ (hδe.trans (by norm_num)) n).symm.toLinearEquiv
    |>.finiteDimensional

theorem orbit_higher_isZero (n : ℕ) : CategoryTheory.Limits.IsZero
    (RationalHomology.group (OrbitSurface Γ) (n + 3)) := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  obtain ⟨δ, hδ, hδe, _, hz, _⟩ := exists_core_betti_counts Γ hf o F hD ho
  exact (hz n).of_iso (coreHomologyIso Γ hf δ hδ (hδe.trans (by norm_num)) (n + 3))

/-- Euler is defined by the finite Betti sum on the actual space, not by polygon counts. -/
def orbitEuler (hf : OrbitSurface.area Γ univ ≠ ⊤) : ℤ :=
  letI := orbit_finite Γ hf 0
  letI := orbit_finite Γ hf 1
  letI := orbit_finite Γ hf 2
  (Module.finrank ℚ (RationalHomology.group (OrbitSurface Γ) 0) : ℤ) -
    Module.finrank ℚ (RationalHomology.group (OrbitSurface Γ) 1) +
    Module.finrank ℚ (RationalHomology.group (OrbitSurface Γ) 2)

theorem orbit_euler_counts (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) :
    orbitEuler Γ hf = (actualFiniteVertexCycleCount Γ hf o F hD : ℤ) -
      actualUnorientedEdgeCount Γ hf o F hD + 1 := by
  obtain ⟨δ, hδ, hδe, _, _, he⟩ := exists_core_betti_counts Γ hf o F hD ho
  change (Module.finrank ℚ (RationalHomology.group (OrbitSurface Γ) 0) : ℤ) -
    Module.finrank ℚ (RationalHomology.group (OrbitSurface Γ) 1) +
    Module.finrank ℚ (RationalHomology.group (OrbitSurface Γ) 2) = _
  rw [finrank_coreHomologyIso Γ hf δ hδ (hδe.trans (by norm_num)) 0,
    finrank_coreHomologyIso Γ hf δ hδ (hδe.trans (by norm_num)) 1,
    finrank_coreHomologyIso Γ hf δ hδ (hδe.trans (by norm_num)) 2]
  exact he

/-- Original ENNReal quotient area, with its actual count-defect normalization. -/
theorem area_euler : OrbitSurface.area Γ univ =
    ENNReal.ofReal (-2 * Real.pi * (orbitEuler Γ hf : ℝ)) := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  rw [area_actual_polygon_counts Γ hf o F hD, orbit_euler_counts Γ hf o F hD ho]
  congr 1
  push_cast
  ring

/-- The real formula uses the already proved nonnegative count defect; ENNReal is not coerced. -/
theorem toReal_area_euler : (OrbitSurface.area Γ univ).toReal =
    -2 * Real.pi * (orbitEuler Γ hf : ℝ) := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  rw [toReal_area_actual_polygon_counts Γ hf o F hD, orbit_euler_counts Γ hf o F hD ho]
  push_cast
  ring

end WP.Topology.RationalActualCoreEuler
