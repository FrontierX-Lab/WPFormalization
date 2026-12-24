import Papers.WP.Proof.Local.SamplingCounting.LocalFinite
import Mathlib.MeasureTheory.Measure.Continuity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology MeasureTheory
open scoped ENNReal
namespace WP.V5.Local.SamplingCounting
open WP.V5.Local WP.V5.Local.Representation

/-- The literal complete counting measure of an actual closed discrete TF
PSL subgroup is Borel in the inherited Chabauty space. The full measure may
be infinite; only fixed precompact restrictions are finite. -/
theorem measurable_subgroupCounting :
    Measurable (fun Gamma : SurfaceGroup => subgroupCounting Gamma.val) := by
  let E : CompactExhaustion PSL2 := CompactExhaustion.choice PSL2
  let U : ℕ → Set PSL2 := fun n => interior (E n)
  have hcover : ⋃ n, U n = univ := by
    apply univ_subset_iff.mp
    intro x _
    obtain ⟨n,hn⟩ := E.exists_mem x
    exact mem_iUnion.mpr ⟨n+1,E.subset_interior_succ n hn⟩
  have hmono : Monotone U := fun _ _ h => interior_mono (E.subset h)
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he : (fun Gamma : SurfaceGroup => subgroupCounting Gamma.val s) =
      (fun Gamma => ⨆ n : ℕ, ((subgroupCounting Gamma.val).restrict (U n)) s) := by
    funext Gamma
    have hmonos : Monotone (fun n : ℕ => s ∩ U n) :=
      fun _ _ h _ hx => ⟨hx.1, hmono h hx.2⟩
    have hc : ⋃ n, s ∩ U n = s := by rw [← inter_iUnion,hcover,inter_univ]
    simp only [Measure.restrict_apply hs]
    simpa only [hc] using (hmonos.measure_iUnion (μ := subgroupCounting Gamma.val))
  rw [he]
  apply Measurable.iSup
  intro n
  exact (Measure.measurable_coe hs).comp
    (measurable_windowCounting (U n) isOpen_interior (E n) (E.isCompact n) interior_subset)

end WP.V5.Local.SamplingCounting
