import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativeRank

/-! A physical twist has the same tangent in every FN chart for the same pants curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

namespace Drop.Genus

variable {g n : ℕ} {h : 2 < 2 * g + n}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel d₀
local notation "J₀" => SmoothCurves.rotation d₀
variable {i : Index (families h)} {x : RealModel (WP.dimension g n)}

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
    {D : ReferencePants G P g}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P 0}

theorem native_twist_change (F B : ClassicalFNCoordinates D 0)
    (A : V ≃L[ℝ] V)
    (ha : HasStrictFDerivAt (coords F ∘ m) A.toContinuousLinearMap x)
    (hb : DifferentiableAt ℝ (coords B ∘ m) x) (j : Fin d₀) :
    fderiv ℝ (coords B ∘ m) x (A.symm (twist j)) = twist j := by
  let f := coords F ∘ m
  let z := fun t : ℝ => f x + t • twist j
  have hz : z 0 = f x := by simp [z]
  have hd : HasDerivAt z (twist j) 0 := by
    simpa [z] using (((hasDerivAt_id' (0 : ℝ)).smul_const (twist j)).const_add (f x))
  let r := ha.localInverse f A x
  have hr : HasFDerivAt r A.symm.toContinuousLinearMap (z 0) := by
    rw [hz]
    exact ha.to_localInverse.hasFDerivAt
  have ht : Tendsto z (𝓝 0) (𝓝 (f x)) := by
    simpa only [hz] using (show Tendsto z (𝓝 0) (𝓝 (z 0)) from hd.continuousAt)
  have he : ∀ᶠ t in 𝓝 0, (coords B ∘ m) (r (z t)) = coords B (m x) + t • twist j := by
    filter_upwards [ht.eventually ha.eventually_right_inverse] with t hu
    obtain ⟨y,hy,_⟩ := Moves.exists_unique F j (m x) t
    have hmy : m (r (z t)) = y := (coords_measurable F).injective
      (hu.trans (hy.affine F).symm)
    rw [Function.comp_apply,hmy,hy.affine B]
  have h₀ : (r ∘ z) 0 = x := by
    rw [Function.comp_apply,hz]
    exact ha.localInverse_apply_image
  have hB : HasFDerivAt (coords B ∘ m) (fderiv ℝ (coords B ∘ m) x) ((r ∘ z) 0) := by
    rw [h₀]
    exact hb.hasFDerivAt
  have hm : HasDerivAt (fun t : ℝ => coords B (m x) + t • twist j) (twist j) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (twist j)).const_add (coords B (m x)))
  exact (hB.comp_hasDerivAt 0 (hr.comp_hasDerivAt 0 hd)).unique (hm.congr_of_eventuallyEq he)

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
