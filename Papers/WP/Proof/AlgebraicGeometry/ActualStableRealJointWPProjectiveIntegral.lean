import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPIntrinsicGradient

/-! The integrated adjoint trace is computable from the developing maps on the disks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open MeasureTheory
variable {d : ℕ} {ι : Type} [Fintype ι] {x : Model d}
local notation "J₀" => Hermitian.J d

def projectiveDensity (χ : Relative.Cover ι (Hermitian.J d) x)
    (a : ι → Model d × ℂ → ℂ) (u v : Model d) (i : ι) (z : ℂ) :=
  χ.weight i i (x, z) * traceWedge
    (fderiv ℝ (velocityField (intrinsicPath J₀ (a i) x id u)) z)
    (fderiv ℝ (velocityField (intrinsicPath J₀ (a i) x id v)) z)

def projectiveIntegral (χ : Relative.Cover ι (Hermitian.J d) x)
    (a : ι → Model d × ℂ → ℂ) (u v : Model d) :=
  ∑ i, ∫ z, projectiveDensity χ a u v i z

variable {χ : Relative.Cover ι (Hermitian.J d) x} {a : ι → Model d × ℂ → ℂ}
    {f : ι → Model d × ℂ → ℝ}

theorem projective_density (hs : ∀ i, ContDiff ℝ ∞ (f i))
    (h : ∀ i z, locus χ i z → Physical.Liouville.Charts (f i) (a i) (x, z)) :
    projectiveDensity χ a = traceDensity χ f := by
  funext u v i z
  by_cases hw : χ.weight i i (x, z) = 0
  · simp only [projectiveDensity, traceDensity, hw, zero_mul]
  have ha := h i z (Or.inl (subset_tsupport _ hw))
  have hv (t : Model d) : fderiv ℝ (velocityField (intrinsicPath J₀ (a i) x id t)) z =
      fderiv ℝ (velocityField (developedPath J₀ (f i) (a i) x id t)) z :=
    (velocity_germ J₀ (a i) t (log_recovered ha) (continuousAt_id (x := z))).fderiv_eq.symm
  rw [projectiveDensity, hv, hv, traceDensity]
  exact congrArg (fun r => χ.weight i i (x, z) * r) (developed_trace J₀ (hs i) ha u v)

theorem projective_integral (hs : ∀ i, ContDiff ℝ ∞ (f i))
    (h : ∀ i z, locus χ i z → Physical.Liouville.Charts (f i) (a i) (x, z)) :
    projectiveIntegral χ a = integrated χ f := by
  funext u v
  simp only [projectiveIntegral, integrated, projective_density hs h]

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
