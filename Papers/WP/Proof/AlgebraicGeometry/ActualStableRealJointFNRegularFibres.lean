import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNGeometric

/-! Use only fibres over regular FN values to count the actual marked sheets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)


variable {m : ℕ} (W : (domains hr).FiniteCover m)
  (π : Fin m → RealModel (WP.dimension g n) → BorderedWP.Moduli P L)
  (α : Fin m → RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)
  (S : Fin m → Set (RealModel (WP.dimension g n)))

open Pieces


theorem registered_on_fibres (hπ : ∀ i, Measurable (π i))
    (hS : ∀ i, MeasurableSet (S i)) (hs : ∀ i, S i ⊆ (W.piece i).realSupport)
    (hd : ∀ i, ∀ᵐ y : V, weighted (comparisons hr) W (derivativeDensity α) i y ≠ 0 →
      y ∈ S i)
    (hobj : ∀ᵐ z : V, ∀ x : BorderedWP.MarkedClass P L, coords F x = z →
      ∃ Y : Object g n, Nonempty (BorderedWP.actualStabilizer P L C x ≃ (Y ⟶ Y)) ∧
        ∀ i, Recognizes hr (π i) (W.piece i) (S i) Y x)
    (hloc : Uniformizes F O π α S) :
    Registered hr F O W π (derivativeDensity α) := by
  intro a
  let T := quotient F '' region F O a
  have hT : MeasurableSet T := by
    unfold T
    rw [region_image]
    exact O.image_measurable a
  let K (i : Fin m) := S i ∩ π i ⁻¹' T
  have hK (i : Fin m) : K i ⊆ (W.piece i).realSupport := inter_subset_left.trans (hs i)
  have hu (i : Fin m) : ∀ᵐ y : V, π i y ∈ quotient F '' region F O a →
      weighted (comparisons hr) W (derivativeDensity α) i y ≠ 0 → y ∈ K i := by
    filter_upwards [hd i] with y hy
    exact fun ht h' => ⟨hy h',ht⟩
  let R (i : Fin m) : Refinement F O a (π i) (α i) (K i) :=
    (refine_packets F O a (π i) (α i) ((hS i).inter (hπ i hT))
      (fun y hy => hloc a i y hy.1 hy.2)).some
  refine ⟨⟨fun i => (R i).tiles (hu i),?_,?_⟩⟩
  · filter_upwards [hobj] with z hz
    rintro ⟨x,hx,rfl⟩
    obtain ⟨Y,⟨e⟩,hY⟩ := hz x rfl
    obtain ⟨k,u,hk,⟨b⟩⟩ := (domains hr).covers (atlas hr) Y
    refine ⟨k,u,hk,fun i => ?_⟩
    have he : Recognizes hr (π i) (W.piece i) (K i) Y x := by
      intro y hy
      rw [hY i y hy]
      refine ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
      rw [mem_preimage,h.2,← quotient_coords F]
      exact mem_image_of_mem _ (mem_image_of_mem _ hx)
    exact (R i).hit_sheets hr (W.piece i) Y x e (hK i) he (Groupoid.inv b) (hu i) hx
  filter_upwards with x
  intro _ i b j hj
  obtain ⟨h₁,h₂⟩ := (R i).cell_pair b j hj
  exact signed_jacobian h₁ h₂

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
