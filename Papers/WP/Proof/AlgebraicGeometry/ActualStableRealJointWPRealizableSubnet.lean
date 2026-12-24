import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableModuliLimit

/-! Compact coordinate cores preserve the original representation in the chosen ultrafilter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Surface

open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
variable (h : 2 < 2 * g + n)
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0
  (actualGeometricMarkingGroup (Pₙ))
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "Iₙ" => Index (families h)
local notation "Raw" => BorderedWP.MarkedRepresentation (Pₙ) 0
local notation "Yₙ" i:max z:max => Pieces.curve (domains h) i (complexify (WP.dimension g n) z)


theorem realizes_core {N : ℕ} (U : (domains h).FiniteCover N) {r : Raw}
    (hr : Realizable h r) :
    ∃ t : Fin N, ∃ z ∈ (U.piece t).support, ∃ _ : Smooth
      ((domains h).curve (U.piece t).target z).prestable.projection,
      UniformizedBy h ((domains h).curve (U.piece t).target z) r := by
  obtain ⟨Y,hY,K,hK⟩ := hr
  obtain ⟨i,y,hy,⟨e⟩⟩ := (domains h).covers (atlas h) Y
  obtain ⟨t,ht⟩ := U.covers i y hy
  obtain ⟨z,hz,_,⟨b⟩⟩ := (U.piece t).active_iff.mp ht
  let c := (Groupoid.inv (e ≫ b))
  let _ := smooth_transfer (e ≫ b) hY
  refine ⟨t,z,hz,_,(analyticTransport h c).trans K,?_⟩
  intro m
  change K (transport h c (marked h m)) = _
  rw [transport_marked,hK]

theorem realizable_subnet {I : Type} (l : Ultrafilter I) (r : I → Raw)
    (hr : ∀ᶠ j in (l : Filter I), Realizable h (r j)) :
    ∃ (i : Iₙ) (u : I → V) (x : V),
      complexify d₀ x ∈ (domains h i).coordinates.domain ∧ Tendsto u (l : Filter I) (𝓝 x) ∧
      ∀ᶠ j in (l : Filter I), ∃ (hs : u j ∈ smoothOpen h i),
        @UniformizedBy g n h (Yₙ i(u j)) hs.2 (r j) := by
  classical
  let _ := actual_compact h
  obtain ⟨N,⟨U⟩⟩ := (domains h).finite_cover (comparisons h)
  obtain ⟨t,ht⟩ := Ultrafilter.eventually_exists_iff.mp (hr.mono fun _ hj => realizes_core h U hj)
  let T := U.piece t
  let v (j : I) := Classical.epsilon fun z => z ∈ T.support ∧
    ∃ _ : Smooth ((domains h).curve T.target z).prestable.projection,
      UniformizedBy h ((domains h).curve T.target z) (r j)
  have hv : ∀ᶠ j in (l : Filter I), v j ∈ T.support ∧
      ∃ _ : Smooth ((domains h).curve T.target (v j)).prestable.projection,
        UniformizedBy h ((domains h).curve T.target (v j)) (r j) :=
    ht.mono fun _ hj => Classical.epsilon_spec hj
  obtain ⟨z,hz,hv'⟩ := T.compact.ultrafilter_le_nhds' (l.map v) (hv.mono fun _ hj => hj.1)
  let c := complexify d₀
  have hm : Tendsto v (l : Filter I) (𝓝 z) := hv'
  refine ⟨T.target,c.symm ∘ v,c.symm z,?_,(c.symm.continuous.tendsto _).comp hm,?_⟩
  · rw [ContinuousLinearEquiv.apply_symm_apply]
    exact T.inside hz
  filter_upwards [hv] with j hj
  obtain ⟨hu,hs,hj⟩ := hj
  have h₁ : ∃ _ : Smooth ((domains h).curve T.target (c (c.symm (v j)))).prestable.projection,
      UniformizedBy h ((domains h).curve T.target (c (c.symm (v j)))) (r j) := by
    rw [c.apply_symm_apply]
    exact ⟨hs,hj⟩
  have h₂ : c (c.symm (v j)) ∈ (domains h T.target).coordinates.domain := by
    rw [c.apply_symm_apply]
    exact T.inside hu
  exact ⟨⟨h₂,h₁.choose⟩,h₁.choose_spec⟩

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
