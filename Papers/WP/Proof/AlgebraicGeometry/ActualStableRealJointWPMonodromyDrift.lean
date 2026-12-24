import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMonodromySlide

/-! Germs of physical frames transform by the word itself, including the horizontal drift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.ScreenedFiniteCap WPSource

namespace Physical.Holonomy.Goldman.Periods.Reflection

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open scoped UpperHalfPlane
local notation "SL₂" => SL(2, ℝ)

open Pieces.Moving
variable {d : ℕ} {x v : Model d} {p : ℂ} {g h : Model d × ℂ → ℂ}
local notation "W₀" => (ver (Model d) 1, ver (Model d) Complex.I)
local notation "X" => Model d

variable (J : Model d →L[ℝ] Model d)

theorem markedPath_change {a : X → PSL2} (hg : ∀ᶠ y in 𝓝 (x, p), RegularMap g y)
    (hh : ∀ᶠ y in 𝓝 (x, p), ∃ A : SL₂, proj A = a y.1 ∧
      fibreMap h y =ᶠ[𝓝 y.2] mobiusComplex A ∘ fibreMap g y) (v : X) :
    ∀ᶠ t : ℝ in 𝓝 0, markedPath J h x v p t =
      a (x + t • v) * markedPath J g x v p t := by
  have hk : ∀ᶠ y in 𝓝 (x, p), fibreLog h y = fibreLog g y ∧
      ∀ t, markedFrame h y t = a y.1 * markedFrame g y t := by
    filter_upwards [hg, hh] with y hy he
    obtain ⟨A, ha, hA⟩ := he
    rw [← ha]
    exact markedFrame_change hy A hA
  have he : asComplex (fibreLog h) =ᶠ[𝓝 (x, p)] asComplex (fibreLog g) :=
    (show fibreLog h =ᶠ[𝓝 (x, p)] fibreLog g from
      hk.mono fun _ hy => hy.1).fun_comp Complex.ofReal
  have hl := lift_germ he W₀ (basePair J v)
  have hd := (dz_germ W₀ hl).self_of_nhds
  have hu : slide J h x v p = slide J g x v p := by
    unfold slide
    rw [hl.self_of_nhds]
  filter_upwards [(slide_zero J g x v p).eventually hk] with t ht
  rw [markedPath, hu, hd, ht.2]
  rfl

theorem mirror_jet {a : ℝ → PSL2} {U : Mat} (h : Jet a U) :
    Jet (reflectingPSL ∘ a) (mirror U) := by
  obtain ⟨A, hA, hd⟩ := h
  refine ⟨mirrorSL ∘ A, hA.mono fun t ht => (mirror_proj (A t)).trans
    (congrArg reflectingPSL ht), fun i j => ?_⟩
  change HasDerivAt (fun t => mirror (A t).val i j)
    ((mirror U * mirror (A 0).val) i j) 0
  rw [← mirror_mul]
  simp only [mirror_entries]
  fin_cases i <;> fin_cases j
  · exact hd 0 0
  · exact (hd 0 1).neg
  · exact (hd 1 0).neg
  exact hd 1 1


end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
