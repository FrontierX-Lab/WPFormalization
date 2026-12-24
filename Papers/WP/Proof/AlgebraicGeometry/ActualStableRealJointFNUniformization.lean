import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHitSheets

/-! Constructing all sheet labels and compatible lifts from local marked uniformization. -/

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

/-- At a physical point, only an object, its automorphisms and the set of points
isomorphic to it are needed. No prior assignment of individual lifted arrows is needed. -/
def Classifies : Prop :=
  ∀ x : BorderedWP.MarkedClass P L, ∃ Y : Object g n,
    Nonempty (BorderedWP.actualStabilizer P L C x ≃ (Y ⟶ Y)) ∧
      ∀ i, Recognizes hr (π i) (W.piece i) (S i) Y x

def Uniformizes : Prop :=
  ∀ (a : ℕ) i, ∀ y ∈ S i, π i y ∈ quotient F '' region F O a →
    ∃ U : Packet F O a (π i) (α i), U.site ∈ 𝓝 y

theorem compares_of_markings (hπ : ∀ i, Measurable (π i))
    (hS : ∀ i, MeasurableSet (S i)) (hs : ∀ i, S i ⊆ (W.piece i).realSupport)
    (hd : ∀ i, ∀ᵐ y : V, (W.normalized (comparisons hr) i).realWeight y ≠ 0 → y ∈ S i)
    (hobj : Classifies hr (C := C) W π S) (hloc : Uniformizes F O π α S) :
    Compares hr F O W π α := by
  intro a
  let T := quotient F '' region F O a
  have hT : MeasurableSet T := by
    unfold T
    rw [region_image]
    exact O.image_measurable a
  let K (i : Fin m) := S i ∩ π i ⁻¹' T
  have hK (i : Fin m) : K i ⊆ (W.piece i).realSupport := inter_subset_left.trans (hs i)
  have hu (i : Fin m) : ∀ᵐ y : V, π i y ∈ quotient F '' region F O a →
      (W.normalized (comparisons hr) i).realWeight y ≠ 0 → y ∈ K i := by
    filter_upwards [hd i] with y hy
    exact fun ht h' => ⟨hy h',ht⟩
  let R (i : Fin m) : Refinement F O a (π i) (α i) (K i) :=
    (refine_packets F O a (π i) (α i) ((hS i).inter (hπ i hT))
      (fun y hy => hloc a i y hy.1 hy.2)).some
  refine ⟨⟨fun i => (R i).tiles (hu i),?_⟩,?_⟩
  · filter_upwards with z
    rintro ⟨x,hx,rfl⟩
    obtain ⟨Y,⟨e⟩,hY⟩ := hobj x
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
  exact (R i).cell_pair b j hj

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
