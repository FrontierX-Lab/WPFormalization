import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalEndCutoffComposition
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReferenceCutoffClosedDomain
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalEndLocalTransport
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives

/-! A cutoff equal to one around the other cutoff's support commutes
there with the literal closed differential graphs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane ContDiff NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.MarkedQuotientTransport WP.V5.Stage1.CriticalTrials WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.IsometricTransplant WP.V5.Stage1.LocalTrialTransport

variable (H G : Subgroup SL(2, ℝ)) (hHG : H ≤ G)
  [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- The compact raw source test transported by the adjoint cutoff belongs
to the original surface graph. Pulling that entire graph pair back by an
outer cutoff with value one on the support gives the original model
graph pair of the cut test. -/
theorem actual_separated_end_cutoff_compact_graph
    (V : Set ℍ) (hOpen : IsOpen V)
    (hV : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hLift : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (χ κ : ActualPDE.Surface H → ℂ) (M : ℝ≥0)
    (hκ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift H κ) ActualPDE.upperHalfPlaneSet)
    (hκReal : ∀ x, star (κ x) = κ x)
    (hκBound : ∀ x ∈ OrbitSurface.projection H '' V, ‖κ x‖ ≤ M)
    (hκSupp : tsupport κ ⊆ OrbitSurface.projection H '' V)
    (hχOff : ∀ x ∉ OrbitSurface.projection H '' V, χ x = 0)
    (hχOne : ∀ x ∈ tsupport κ, χ x = 1)
    (T U : ActualPDE.L2Space G →L[ℂ] ActualPDE.L2Space H)
    (hT : ∀ u : ActualPDE.L2Space G, T u =ᵐ[ActualPDE.surfaceArea H]
      fun x => χ x * u (SubgroupLoops.inclusion H G hHG x))
    (hU : ∀ u : ActualPDE.L2Space G, U u =ᵐ[ActualPDE.surfaceArea H]
      fun x => κ x * u (SubgroupLoops.inclusion H G hHG x))
    (p : compactCoreGraph H) :
    ∃ q : compactCoreGraph G, q.val.1 = U.adjoint p.val.1 ∧
      (T q.val.1,T q.val.2) ∈ compactCoreGraph H := by
  let B := OrbitSurface.projection H '' V
  let C := OrbitSurface.projection G '' V
  let μ := ActualPDE.surfaceArea H
  let ν := ActualPDE.surfaceArea G
  let e := SubgroupLoops.inclusion H G hHG
  have hB : IsOpen B := (OrbitSurface.isOpenQuotientMap_projection H).isOpenMap _ hOpen
  have hC : IsOpen C := (OrbitSurface.isOpenQuotientMap_projection G).isOpenMap _ hOpen
  obtain ⟨E,hE,hMP,hLocal,_⟩ := exists_original_end_bilateral_transport H G hHG V hOpen hV hLift
  have he : MeasurePreserving e (μ.restrict B) (ν.restrict C) :=
    end_inclusion_measurePreserving H G hHG V hOpen hV hLift
  have hQP : Measure.QuasiMeasurePreserving e (μ.restrict B) ν :=
    he.quasiMeasurePreserving.mono_right Measure.restrict_le_self.absolutelyContinuous
  obtain ⟨u,_,hu,_,hcu,_,hU₀,_⟩ := (compactCoreGraph_mem_iff H p.val).mp p.property
  let f (x : ActualPDE.Surface H) := κ x * u x
  have hfK : HasCompactSupport f := hcu.mul_left
  have hfSupp : tsupport f ⊆ tsupport κ := tsupport_mul_subset_left
  have hfLift : ActualPDE.zeroExtendedLift H f =
      ActualPDE.zeroExtendedLift H κ * ActualPDE.zeroExtendedLift H u := by
    funext w
    by_cases hw : 0 < w.im
    · simp only [f,ActualPDE.zeroExtendedLift,dite_eq_left hw,Pi.mul_apply]
    · simp only [ActualPDE.zeroExtendedLift,dite_eq_right hw,Pi.mul_apply,mul_zero]
  have hfS : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift H f) ActualPDE.upperHalfPlaneSet := by
    rw [hfLift]
    exact hκ.mul hu.1
  have hfC := actual_complex_surface_continuous H f (hfS.of_le (by simp))
  have hf : ActualPDE.IsSmoothSquareIntegrable H f := ⟨hfS,hfC.memLp_of_hasCompactSupport hfK⟩
  obtain ⟨g,_,_,hg,hΔg⟩ := exists_actual_compact_laplacian H f hfS hfK
  have hgSupp : tsupport g ⊆ tsupport f := actual_companion_tsupport_subset H f g hΔg
  obtain ⟨hf',hg',hf'K,hΔg',_,_⟩ := actual_isometric_raw_transport H G hC E hLocal
    f g hf hfK (hfSupp.trans hκSupp) hΔg
  let F := transport E (fun x : B => f x.val)
  let G' := transport E (fun x : B => g x.val)
  let qVal : ActualPDE.L2Space G × ActualPDE.L2Space G := (hf'.2.toLp F,hg'.toLp G')
  have hq : qVal ∈ compactCoreGraph G := (compactCoreGraph_mem_iff G qVal).mpr
    ⟨F,G',hf',hg',hf'K,hΔg',rfl,rfl⟩
  let q : compactCoreGraph G := ⟨qVal,hq⟩
  refine ⟨q,?_,?_⟩
  · let hκC := actual_complex_surface_continuous H κ (hκ.of_le (by simp))
    have hκOff (x : ActualPDE.Surface H) (hx : x ∉ B) : κ x = 0 := by
      by_contra hn
      exact hx (hκSupp (subset_tsupport κ hn))
    obtain ⟨hA,hAdj⟩ := measured_end_cutoff_adjoint_readout μ ν B C hB hC E hMP e hE
      κ hκC.measurable M hκBound hκOff U hU u hu.2
    change hf'.2.toLp F = U.adjoint p.val.1
    rw [← hU₀,hAdj]
    apply Lp.ext
    exact hf'.2.coeFn_toLp.trans (by simpa only [hκReal,f,F] using hA.coeFn_toLp.symm)
  · have hRead (w : ActualPDE.Surface H → ℂ) (hw : tsupport w ⊆ tsupport κ)
        (hwL : MemLp w 2 μ) (hw' : MemLp (transport E (fun x : B => w x.val)) 2 ν) :
        T (hw'.toLp (transport E (fun x : B => w x.val))) = hwL.toLp w := by
      apply Lp.ext
      refine (measured_region_cutoff_readout_of_memLp μ ν B hB.measurableSet e hQP χ hχOff T hT _ hw').trans ?_
      have hRaw : (fun x => χ x * transport E (fun y : B => w y.val) (e x)) =ᵐ[μ] w := by
        apply ae_of_all
        intro x
        change χ x * transport E (fun y : B => w y.val) (e x) = w x
        have hVal : χ x * w x = w x := by
          by_cases hx : x ∈ tsupport κ
          · rw [hχOne x hx,one_mul]
          · have he : w x = 0 := by
              by_contra hn
              exact hx (hw (subset_tsupport w hn))
            rw [he,mul_zero]
        by_cases hx : x ∈ B
        · let a : B := ⟨x,hx⟩
          have hR : transport E (fun y : B => w y.val) (E a).val = w x := by
            rw [transport_on,E.symm_apply_apply]
          rw [hE a] at hR
          exact (congrArg (fun z => χ x * z) hR).trans hVal
        · have he : w x = 0 := by
            by_contra hn
            exact hx (hκSupp (hw (subset_tsupport w hn)))
          rw [hχOff x hx,zero_mul,he]
      exact hRaw.trans hwL.coeFn_toLp.symm
    change (T (hf'.2.toLp F),T (hg'.toLp G')) ∈ compactCoreGraph H
    rw [hRead f hfSupp hf.2 hf'.2,hRead g (hgSupp.trans hfSupp) hg hg']
    exact Submodule.subset_span ⟨f,g,hf,hg,hfK,hΔg,rfl,rfl⟩

end WP.V5.Spectral.SchulzeExact
