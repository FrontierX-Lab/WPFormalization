import Papers.WP.Proof.Spectral.Targets.HeckeModelIntensity
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveClasses
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Literal actual model objects. Euler products are only given their source
analytic meaning on their convergence domain; no arbitrary continuation,
regularized zeta function, eta or desired uniform bound is a field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ModelZeta
open Complex Set
open WP.V5.Task2.CriticalMoving.Next WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

/-- The open complex right half-plane, with its actual real-part inequality. -/
def rightHalfPlane (sigma : ℝ) : Set ℂ := {z | sigma<z.re}

/-- The individual primitive-waist Euler factor. -/
def waistBaseFactor (s : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  1-Complex.exp (-((z+(j:ℂ))*(s:ℂ)))

def waistBaseProduct (s : ℝ) (z : ℂ) : ℂ := ∏'j:ℕ,waistBaseFactor s j z

/-- EXACT source D_s: both oriented waist conjugacy classes are retained. -/
def waistFactor (s : ℝ) (z : ℂ) : ℂ := ∏'j:ℕ,(waistBaseFactor s j z)^2

/-- Original squared Euler product on the literal two-parabolic group.
Classes.Primitive is modulo inverse, so the square restores orientations. -/
def actualEulerProduct (s : Waist) (z : ℂ) : ℂ :=
  ∏'a:Classes.Primitive (actualFunnelGroup s),
    ∏'j:ℕ,(1-Complex.exp (-((z+(j:ℂ))*(Classes.length (actualFunnelGroup s) a:ℂ))))^2

/-- The spectral factor uses the FIXED actual Hecke model energy. -/
def spectralFactor (s : ℝ) (z : ℂ) : ℂ := (modelEnergy s:ℂ)-z*(1-z)

/-- The elementary source series for D_s'/D_s, indexed by every k>=1. -/
def waistLogSeries (s : ℝ) (z : ℂ) : ℂ :=
  2*∑'k:ℕ,(s:ℂ)*Complex.exp (-z*((k+1:ℕ):ℂ)*(s:ℂ))/
    (1-Complex.exp (-(((k+1:ℕ):ℂ)*(s:ℂ))))

end WP.V5.Spectral.ModelZeta
