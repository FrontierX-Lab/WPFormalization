import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshHeat
import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshResistance
import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshPresmoothing
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalN1CutoffMean

/-! The intrinsic mean bad-label estimate on the original WP source. -/
noncomputable section
set_option autoImplicit false

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.CuspOpening

open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.ActualFilledNormal
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CuspAngularNorm
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

section OriginalWP

universe u v w z

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Spectral.ModifiedArea

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  {A : AmbientRealization H} {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)

set_option maxHeartbeats 3500000 in
-- The original WP measure and geometric dictionary are both used in the estimate.
open _root_.Classical in
include T MI Slices in
theorem wp_actual_mesh_bad_label_mean :
    ∃ (M : NNReal) (u₀ E Q C₀ : ℝ),
      1 < u₀ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₀ ∧
      ∀ (n : ℕ), 3 ≤ n → ∀ (hs : WP.Stable 0 n) (u : ℝ), u₀ ≤ u →
        meanBadLabelFraction (wpProbability G 0 n) n (fun X j =>
          let C := (W.typeData 0 n hs).sourceCusps X
          letI := C.discrete
          letI := C.free
          ¬ HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M
            (ENNReal.ofReal (Q*u)) (ENNReal.ofReal (E/Real.log u))) ≤
          ENNReal.ofReal (C₀*resistanceFailureRate u) := by
  let α : ℝ := 1 / 8
  have hα₀ : 0 < α := by norm_num [α]
  have hα : α < 1 / 2 := by norm_num [α]
  obtain ⟨R, hR, hSmooth⟩ := TimeOne.fixed_time_uniform_radius α hα₀ hα
  obtain ⟨A, L, D, P, dv, dc, hA, _, _, hP, htri⟩ := actual_uniform_presmoothing R hR.le
  obtain ⟨c, hc, hcount⟩ := filled_sphere_resistance_count A L D (2 * dv) hA
  obtain ⟨u₀, E, Q, hu₀, hE, _, hgood⟩ := htri c hc
  obtain ⟨C₀, hC, hmean⟩ := original_wp_bad_cusp_mean_bound W T MI Slices dc P c hP hc
  let J := max E Q
  have hJE : E ≤ J := le_max_left _ _
  have hJQ : Q ≤ J := le_max_right _ _
  obtain ⟨M, C₁, hC₁, hsmooth⟩ := hSmooth J (hE.trans_le hJE)
  refine ⟨M, u₀, C₁, C₁, C₀, hu₀, hC₁, hC₁.le, hC, ?_⟩
  intro n hn hs u hu
  let a := ENNReal.ofReal (C₁ * u)
  let b := ENNReal.ofReal (C₁ / Real.log u)
  let Ω := G.Moduli 0 n (fun _ => 0)
  let C (X : Ω) := (W.typeData 0 n hs).sourceCusps X
  let _ (X : Ω) := (C X).discrete
  let _ (X : Ω) := (C X).free
  let root (X : Ω) : FilledPoint (C X).lift.group :=
    oldPoint (C X).lift.group (OrbitSurface.projection (C X).lift.group UpperHalfPlane.I)
  let S (X : Ω) := sourcePointed (C X) (root X)
  let mesh (X : Ω) : ClosedSurfaceTriangulation (S X) A L D :=
    (hgood _ _ (C X) (root X)).choose
  have hspec (X : Ω) := (hgood _ _ (C X) (root X)).choose_spec
  let V (X : Ω) := (mesh X).Vertex
  let _ (X : Ω) : Fintype (V X) := (mesh X).vertexFinite
  let graph (X : Ω) := triangleOneSkeleton (mesh X).vertices
  let assign (X : Ω) : Fin n → V X := (hspec X).2.2.choose
  let fail (X : Ω) (i : Fin n) := ¬HasOriginalCuspCutoff (C X).lift.group
    ((C X).atlas.generator ((C X).labels i)) M a b
  refine hmean n hn hs u (hu₀.le.trans hu) V graph assign fail
    (fun X => (hspec X).1) ?_ (fun X => (hspec X).2.2.choose_spec.1) ?_
  · intro X
    have hS : Nonempty (S X ≃ₜ WP.Topology.StandardOrientable.model 0 0) :=
      wp_filled_sphere WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping
        W n hs X
    exact hcount _ n (C X) (root X) hS (mesh X)
      (hspec X).2.1 u (hu₀.le.trans hu)
  intro X i hbad
  by_contra hnot
  have hex : ∃ B : Finset (V X), (B.card : ℝ) ≤ c⁻¹ * u ∧
      ENNReal.ofReal (c * Real.log u) ≤ effectiveResistance (graph X) (assign X i) B := by
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  obtain ⟨B', hcard, hres⟩ := hex
  obtain ⟨f, hf, hrange, hplateau, _, henergy, harea⟩ :=
    (hspec X).2.2.choose_spec.2 i u hu B' hcard hres
  let U := closure (cuspRegion (C X).lift.group normInnerCut
    ((C X).atlas.generator ((C X).labels i)))
  have hball (q : OrbitSurface (C X).lift.group) (hq : q ∈ U)
      (y : OrbitSurface (C X).lift.group) (hy : y ∈ ball q R) : f y = 1 :=
    hplateau y ((infDist_le_dist_of_mem hq).trans (mem_ball.mp hy).le)
  have h1 : 1 < u := hu₀.trans_le hu
  have h2 := henergy.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right hJE (Real.log_pos h1).le))
  have h3 := harea.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hJQ (zero_le_one.trans h1.le)))
  obtain ⟨hlip, hφ, hone, hen, haf⟩ :=
    hsmooth (C X).lift.group U f u h1 hf.measurable hrange hball h2 h3
  exact hbad ⟨_, hlip, hφ, hone, haf, hen⟩

end OriginalWP
end WP.V5.CuspOpening
