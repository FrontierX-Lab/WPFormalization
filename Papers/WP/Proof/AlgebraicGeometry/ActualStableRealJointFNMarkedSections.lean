import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNOriginFromSections

/-! The actual complex chart atlas supplies length sections on every physical length fibre. -/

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

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

open scoped Manifold
namespace Origin

local notation "Test" => Set ((V → X₀) × V)

include F in
theorem logs_surjective (l : L₀) : ∃ x : X₀, logs D x = l := by
  let p : PositiveFNDomain g n := ⟨(fun i => Real.exp (l i),0),fun _ => Real.exp_pos _⟩
  refine ⟨F.chart.symm p,?_⟩
  funext i
  rw [logs,← chart_length F,Homeomorph.apply_symm_apply]
  exact Real.log_exp _

def Lifts (D : ReferencePants G P g) (J : Identification g C) (N : Scalar hr L)
    (S : Test) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i,
    ∃ u : V → X₀, ContinuousAt u y ∧
      (∀ᶠ z in 𝓝 y, ∃ h, J.proj ((domains hr).curve i (complexify _ z)) h =
        BorderedWP.forgetMarking P L (u z)) ∧
      ∀ b : MappingClass P M, ∀ᶠ z in 𝓝 y,
        let v := BorderedWP.move P L C b ∘ u
        (v,z) ∈ S ∧ ContinuousAt v z ∧ N.Hamiltonian hr D i v z

theorem marked_section (J : Identification g C) (N : Scalar hr L) (S : Test)
    (h : Lifts hr D J N S) (hp : ∀ i, ∀ x ∈ smoothOpen hr i, N.Positive i x)
    (hrd : Readout F S) (hs : SmoothLengths D S) (l : L₀) : SectionAt D S l := by
  obtain ⟨x,hx⟩ := logs_surjective F l
  obtain ⟨Y,hY,hq,_⟩ := J.realize x
  obtain ⟨i,z,hz,⟨e⟩⟩ := (domains hr).covers (atlas hr) Y
  let y := (complexify d₀).symm z
  have hy : complexify d₀ y = z := (complexify d₀).apply_symm_apply _
  have he : Nonempty (Y ⟶ (domains hr).curve i (complexify d₀ y)) := by
    rw [hy]
    exact ⟨e⟩
  have hm : y ∈ smoothOpen hr i := by
    refine ⟨hy.symm ▸ hz,?_⟩
    let b := Groupoid.inv he.some
    rw [← b.hom_over]
    change Smooth (b.iso.hom ≫ Y.prestable.projection)
    infer_instance
  obtain ⟨u,_,hu,hb⟩ := h i y hm
  obtain ⟨h',he'⟩ := hu.self_of_nhds
  have hw := (J.classify Y _ hY h').mpr he
  obtain ⟨b,hb'⟩ := (C.orbit_fibres (u y) x).mp ((hw.trans he').symm.trans hq)
  let v := BorderedWP.move P L C b ∘ u
  have hv : v y = x := hb'
  rw [← hx,← hv]
  exact section_at hr F N i v y hm (hp _ y hm) (hb b).self_of_nhds.2.2 S hrd hs
    ((hb b).mono fun _ ht => ⟨ht.1,ht.2.1⟩)

end Origin

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
