import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNInverse

/-! A single smoothly marked parametrization supplies all branches in a physical domain. -/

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


variable (a : ℕ) (π : RealModel (WP.dimension g n) → BorderedWP.Moduli P L)
  (α : RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)

local notation "H" => BorderedWP.actualStabilizer P L C (O.centre a)
local notation "B" => Branch (region F O a) (quotient F) π

local notation "Γ₀" => WPSource.MappingClass P M

def coordinates (C : BorderedWP.InversePrecompositionAction P L M)
    (u : V → BorderedWP.MarkedClass P L) (b : Γ₀) : V → V :=
  fun z => coords F (BorderedWP.move P L C b (u z))

def Parametrized (C : BorderedWP.InversePrecompositionAction P L M) (y : V) : Prop :=
  ∃ u : V → BorderedWP.MarkedClass P L, ContinuousAt u y ∧
    (∀ᶠ z in 𝓝 y, π z = BorderedWP.forgetMarking P L (u z)) ∧
    ∀ b : Γ₀, ∀ᶠ z in 𝓝 y, RegularAt g n (coordinates F C u b) (α z) z

theorem packet_of_parametrized {y : V} (h : Parametrized F π α C y)
    (hy : π y ∈ quotient F '' region F O a) : ∃ U : Packet F O a π α, U.site ∈ 𝓝 y := by
  obtain ⟨u,hc,hu,hg⟩ := h
  rw [region_image] at hy
  obtain ⟨x,hx,he⟩ := hy
  obtain ⟨t,ht⟩ := (C.orbit_fibres (u y) x).mp (hu.self_of_nhds.symm.trans he.symm)
  let m (z : V) := BorderedWP.move P L C t (u z)
  have hm : ∀ᶠ z in 𝓝 y, m z ∈ O.domain a :=
    ((C.continuous t).continuousAt.comp hc).eventually
      ((O.domain_open a).eventually_mem
        (show C.action.smul t (u y) ∈ O.domain a by rw [ht]; exact hx))
  let f (b : H) := coordinates F C m b.val
  let _ := C.action
  let _ := O.stabilizer_finite a
  have hf (b : H) : ∀ᶠ z in 𝓝 y, RegularAt g n (f b) (α z) z := by
    have e : f b = coordinates F C u (b.val * t) := by
      funext z
      change coords F (b.val • t • u z) = coords F ((b.val * t) • u z)
      rw [mul_smul]
    rw [e]
    exact hg _
  have hemi (b : H) : ∃ e : OpenPartialHomeomorph V V, ⇑e = f b ∧ y ∈ e.source := by
    obtain ⟨A,hA,_⟩ := (hf b).self_of_nhds
    exact ⟨hA.toOpenPartialHomeomorph _,rfl,hA.mem_toOpenPartialHomeomorph_source⟩
  choose e he hen using hemi
  have hall : ∀ᶠ z in 𝓝 y, m z ∈ O.domain a ∧
      π z = BorderedWP.forgetMarking P L (u z) ∧
      ∀ b, z ∈ (e b).source ∧ RegularAt g n (f b) (α z) z :=
    hm.and (hu.and (eventually_all.mpr (fun b =>
      ((e b).open_source.eventually_mem (hen b)).and (hf b))))
  obtain ⟨U,hsub,hU,hyU⟩ := mem_nhds_iff.mp hall
  have hb (b : H) (z : V) (hz : z ∈ U) :
      f b z ∈ region F O a ∧ π z = quotient F (f b z) ∧ RegularAt g n (f b) (α z) z := by
    obtain ⟨hm',hu',hg'⟩ := hsub hz
    refine ⟨mem_image_of_mem _ ?_,?_,(hg' b).2⟩
    · rw [← O.invariant a b]
      exact mem_image_of_mem _ hm'
    rw [hu']
    unfold f coordinates
    rw [quotient_coords,C.orbit_fibres]
    exact ⟨b.val * t,mul_smul _ _ _⟩
  choose L' hL' hB using fun b => inverse_branch (f b) hU (e b) (he b)
    (fun z hz => ((hsub hz).2.2 b).1) (hb b)
  exact ⟨⟨U,m,fun _ hz => (hsub hz).1,L',hL',fun b z h => (hB b z h).1,
    fun b z h => (hB b z h).2⟩,hU.mem_nhds hyU⟩

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
