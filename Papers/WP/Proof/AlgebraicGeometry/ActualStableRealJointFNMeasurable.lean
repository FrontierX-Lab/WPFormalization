import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNSmooth

/-! Measurability follows from the actual local lifts, including across the omitted locus. -/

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

variable {d : ℕ} {Q : Type} {p π : RealModel d → Q} {D : Set (RealModel d)}
local notation "E" => RealModel d

theorem Branch.preimage [MeasurableSpace Q] (B : Branch D p π) (hp : Measurable p)
    {A : Set Q} (hA : MeasurableSet A) : MeasurableSet (B.target ∩ π ⁻¹' A) := by
  have he : B.target ∩ π ⁻¹' A = B.lift '' (B.source ∩ p ⁻¹' A) := by
    ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,ha⟩
      rw [mem_preimage,B.projects x hx] at ha
      exact ⟨x,⟨hx,ha⟩,rfl⟩
    · rintro ⟨x,⟨hx,ha⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,by rw [mem_preimage,B.projects x hx]; exact ha⟩
  rw [he]
  exact measurable_image_of_fderivWithin (B.measurable.inter (hp hA))
    (f' := B.deriv) (fun x hx => (B.smooth x hx.1).mono inter_subset_left)
    (B.inj.mono inter_subset_left)

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)


variable {m : ℕ} (W : (domains hr).FiniteCover m)
  (π : Fin m → RealModel (WP.dimension g n) → BorderedWP.Moduli P L)
  (α : Fin m → RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)
  (S : Fin m → Set (RealModel (WP.dimension g n)))

theorem measurable_of_packets (hS : ∀ i, MeasurableSet (S i))
    (hloc : Uniformizes F O π α S) (q : BorderedWP.Moduli P L)
    (hq : ∀ i y, y ∉ S i → π i y = q) (i : Fin m) : Measurable (π i) := by
  let Z := Σ a : ℕ, Packet F O a (π i) (α i)
  let _ : Nonempty Z := ⟨⟨0,emptyPacket F O _ _ _⟩⟩
  have hc : ∀ y ∈ S i, ∃ z : Z, z.2.site ∈ 𝓝 y := by
    intro y hy
    have ht : π i y ∈ ⋃ a, BorderedWP.forgetMarking P L '' O.domain a := by
      rw [O.cover]
      exact mem_univ _
    obtain ⟨a,ha⟩ := mem_iUnion.mp ht
    rw [← region_image F O a] at ha
    obtain ⟨U,hU⟩ := hloc a i y hy ha
    exact ⟨⟨a,U⟩,hU⟩
  obtain ⟨f,U,hm,hsub,_,hu⟩ := split_patches (fun z : Z => z.2.site) _ (hS i) hc
  intro A hA
  have h (j : ℕ) : MeasurableSet (U j ∩ π i ⁻¹' A) := by
    have ht := ((f j).2.lift 1).preimage (quotient_measurable F) hA
    rw [(f j).2.same] at ht
    have he := (hm j).inter ht
    rw [← inter_assoc,inter_eq_self_of_subset_left (hsub j)] at he
    exact he
  have he : π i ⁻¹' A = (⋃ j, U j ∩ π i ⁻¹' A) ∪
      ((S i)ᶜ ∩ (fun _ : V => q) ⁻¹' A) := by
    rw [← iUnion_inter,hu]
    ext y
    by_cases hy : y ∈ S i
    · simp [hy]
    simp [hy,hq i y hy]
  rw [he]
  exact (MeasurableSet.iUnion h).union ((hS i).compl.inter (measurable_const hA))

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
