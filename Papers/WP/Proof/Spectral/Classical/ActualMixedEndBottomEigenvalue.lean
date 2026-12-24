import Papers.WP.Proof.Spectral.Classical.ActualBottomEigenvalue
import Papers.WP.Proof.Spectral.Classical.ActualFiniteEndsCompactDefect
import Papers.WP.Proof.Spectral.Classical.ActualOutwardFunnelHardy
import Papers.WP.Proof.Spectral.ActualCuspExclusion.Hardy

/-! A compact truncation by actual cusp and funnel charts provides the subquarter
bottom eigenvalue of the original complete quotient operator. -/

noncomputable section
set_option autoImplicit false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelModes WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Axial.AxisClassification

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual quotient image of the outward period of a hyperbolic element. -/
def actualOutwardFunnelRegion (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) : Set (ActualPDE.Surface Γ) :=
  OrbitSurface.projection Γ '' ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm ''
    (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))

omit [IsCancelSMul Γ ℍ] in
private theorem measurableSet_actualOutwardFunnelRegion (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hInj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    MeasurableSet (actualOutwardFunnelRegion Γ γ hγ) := by
  apply MeasurableSet.image_of_measurable_injOn _ (OrbitSurface.measurable_projection Γ) hInj
  exact (axialFermiChart (γ : SL(2, ℝ)) hγ).symm.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Ioi.prod measurableSet_Ico)

private theorem disjoint_actual_cusp_collar_deep (P : SL(2, ℝ)) (g : Γ)
    (a : ℝ) (ha : 1 ≤ a) (hg : g ∈ primitiveParabolics Γ) (hFrame : inFrame P g = unipotent 1 ∨ inFrame P g = -unipotent 1) :
    Disjoint (actualUnitCuspHeightRegion Γ P (Ioc a (2 * a))) (actualUnitCuspHeightRegion Γ P (Ioi (2 * a))) := by
  rw [Set.disjoint_left]
  rintro z ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
  have hInj := injOn_actualUnitCuspHeightProjection Γ P g hg hFrame
  have hp' : p ∈ Ico (0 : ℝ) 1 ×ˢ Ioi (1 : ℝ) := ⟨hp.1, ha.trans_lt hp.2.1⟩
  have hq' : q ∈ Ico (0 : ℝ) 1 ×ˢ Ioi (1 : ℝ) :=
    ⟨hq.1, (show (1 : ℝ) ≤ 2 * a by linarith).trans_lt hq.2⟩
  have he' := hInj hp' hq' he.symm
  rw [he'] at hp
  exact (not_lt_of_ge hp.2.2) hq.2

/-- Finitely many separated unit cusp and outward funnel charts, covering the
complement of a compact set at the stated depths, suffice for the literal
actual bottom to be an eigenvalue below one quarter. -/
theorem actual_bottom_isEigenvalue_of_cusp_funnel_decomposition
    {X Y : Type*} [Fintype X] [Fintype Y]
    (a : ℝ) (ha : 1 ≤ a) (P : X → SL(2, ℝ)) (g : X → Γ) (hg : ∀ c, g c ∈ primitiveParabolics Γ)
    (hFrame : ∀ c, inFrame (P c) (g c) = unipotent 1 ∨ inFrame (P c) (g c) = -unipotent 1)
    (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Y → Γ)
    (hγ : ∀ j, 2 < |Matrix.trace (γ j : SL(2, ℝ)).val|)
    (hPrim : ∀ j, ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ j)
    (hAxis : ∀ j, range (conjugateAxis (conjugator (γ j) (hγ j))) ⊆ frontier C)
    (hSide : ∀ j, ((conjugator (γ j) (hγ j))⁻¹ • o).re < 0)
    (hDisjoint : Pairwise (Disjoint on Sum.elim
      (fun c : X => actualUnitCuspHeightRegion Γ (P c) (Ioi a))
      (fun j : Y => actualOutwardFunnelRegion Γ (γ j) (hγ j))))
    (hCompact : IsCompact ((⋃ d : X ⊕ Y, Sum.elim
      (fun c : X => actualUnitCuspHeightRegion Γ (P c) (Ioi (2 * a)))
      (fun j : Y => actualOutwardFunnelRegion Γ (γ j) (hγ j)) d)ᶜ))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hBottom : sInf (PartialSpectral.realSpectrum (ActualOperator.laplacian Γ hG)) < 1 / 4) :
    PartialSpectral.IsEigenvalue (ActualOperator.laplacian Γ hG)
      (sInf (PartialSpectral.realSpectrum (ActualOperator.laplacian Γ hG))) := by
  classical
  let F (j : Y) := actualOutwardFunnelRegion Γ (γ j) (hγ j)
  let B : X ⊕ Y → Set (ActualPDE.Surface Γ) :=
    Sum.elim (fun c => actualUnitCuspHeightRegion Γ (P c) (Ioi a)) F
  let T : X ⊕ Y → Set (ActualPDE.Surface Γ) :=
    Sum.elim (fun c => actualUnitCuspHeightRegion Γ (P c) (Ioi (2 * a))) F
  let D : X ⊕ Y → Set (ActualPDE.Surface Γ) :=
    Sum.elim (fun c => actualUnitCuspHeightRegion Γ (P c) (Ioc a (2 * a))) (fun _ => ∅)
  have hF (j : Y) : MeasurableSet (F j) :=
    measurableSet_actualOutwardFunnelRegion Γ (γ j) (hγ j)
      (exterior_fermi_periodCell_injective Γ C hc hconv hgeo hInv o ho (γ j) (hγ j)
        (hPrim j) (hAxis j) (hSide j))
  have hCuspMeas (c : X) (S : Set ℝ) (hS : MeasurableSet S) (hSub : S ⊆ Ioi 1) :
      MeasurableSet (actualUnitCuspHeightRegion Γ (P c) S) :=
    (measurableSet_Ico.prod hS).image_of_measurable_injOn
      (measurable_actualUnitCuspHeightProjection Γ (P c))
      ((injOn_actualUnitCuspHeightProjection Γ (P c) (g c) (hg c) (hFrame c)).mono
        (prod_mono_right hSub))
  have hHeight : Ioi a ⊆ Ioi (1 : ℝ) := Ioi_subset_Ioi ha
  have hI : Ioi (2 * a) ⊆ Ioi a := Ioi_subset_Ioi (by linarith)
  have hB (d : X ⊕ Y) : MeasurableSet (B d) := by
    cases d with
    | inl c => exact hCuspMeas c _ measurableSet_Ioi hHeight
    | inr j => exact hF j
  have hT (d : X ⊕ Y) : MeasurableSet (T d) := by
    cases d with
    | inl c => exact hCuspMeas c _ measurableSet_Ioi (hI.trans hHeight)
    | inr j => exact hF j
  have hD (d : X ⊕ Y) : MeasurableSet (D d) := by
    cases d with
    | inl c => exact hCuspMeas c _ measurableSet_Ioc (Ioc_subset_Ioi_self.trans hHeight)
    | inr _ => exact MeasurableSet.empty
  have hTB (d : X ⊕ Y) : T d ⊆ B d := by
    cases d with
    | inl c => exact image_mono (prod_mono_right hI)
    | inr _ => exact Subset.rfl
  have hDB (d : X ⊕ Y) : D d ⊆ B d := by
    cases d with
    | inl c => exact image_mono (prod_mono_right Ioc_subset_Ioi_self)
    | inr _ => exact empty_subset _
  have hDT (d : X ⊕ Y) : Disjoint (D d) (T d) := by
    cases d with
    | inl c => exact disjoint_actual_cusp_collar_deep Γ (P c) (g c) a ha (hg c) (hFrame c)
    | inr _ => simp [D]
  have hDK (d : X ⊕ Y) : D d ⊆ (⋃ j, T j)ᶜ := by
    intro z hz hu
    obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    by_cases he : d = j
    · subst j
      exact Set.disjoint_left.mp (hDT d) hz hj
    · exact Set.disjoint_left.mp (hDisjoint he) (hDB d hz) (hTB j hj)
  refine ActualOperator.actual_bottom_isEigenvalue_of_compact_defect Γ hG
    (q := (1 / 4 : ℝ)) (C := (5 / 4 : ℝ)) _ hCompact ?_ hBottom
  apply ActualOperator.actual_quarter_compact_defect_of_finite_end_estimates Γ B T D hB hT hD
    hDisjoint hTB hDB hDK
  intro d u hu huC e heM heI he₀ he
  cases d with
  | inl c =>
      have hU : Continuous u := by
        apply (OrbitSurface.continuous_iff Γ u).mpr
        have h := hu.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
          (fun z : ℍ => z.im_pos)
        exact h.congr (fun z => dite_eq_left z.im_pos)
      exact actualUnitCuspHeight_hardy_at_depth Γ (P c) (g c) (hg c) (hFrame c) a ha
        u hu hU.measurable e heM heI he₀ he
  | inr j =>
      change (∫ q in F j, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) ≤
        4 * (∫ q in F j, e q ∂OrbitSurface.area Γ) +
        4 * (∫ q in (∅ : Set (ActualPDE.Surface Γ)), ‖u q‖ ^ 2 ∂OrbitSurface.area Γ)
      rw [setIntegral_empty, mul_zero, add_zero]
      exact actual_outward_wall_hardy Γ C hc hconv hgeo hInv o ho (γ j) (hγ j)
        (hPrim j) (hAxis j) (hSide j) u hu huC e he

end WP.V5.Spectral.Classical
