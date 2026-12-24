import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleCoframe

/-! The first variation of the horizontal Cartan connection is the Beltrami form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory
open scoped Real
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Physical

open scoped ComplexConjugate
open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Liouville
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Holonomy.Goldman

open WP.Geometry.Cohomology
open Relative

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E} (C : Relative.Cover ι J x)

local notation "a₀" => ver E 1
local notation "b₀" => ver E Complex.I
local notation "Z" => (ver E 1, ver E Complex.I)
variable {C} (A : Curvature C)



open scoped Matrix.Norms.Elementwise

def slFrame : (ℂ × ℝ) →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => sl p.1 p.2
      map_add' := by
        intro a b
        exact (sl_add _ _ _ _).symm
      map_smul' := by
        intro c a
        ext i j
        fin_cases i <;> fin_cases j <;> simp [sl,Complex.real_smul] <;> ring }

def CartanPath (J : E →L[ℝ] E) (φ : E × ℂ → ℝ) (v : E) (p : E × ℂ)
    (w : ℂ) (A : ℝ → Mat) : Prop :=
  let L := lift Z (basePair J v) (asComplex φ)
  ∃ (c : ℝ → E × ℂ) (t : ℝ → ℂ) (θ κ : ℝ → ℝ),
    c 0 = p ∧ HasDerivAt c (v, L p) 0 ∧
    t 0 = w ∧ HasDerivAt t (rd (ver E w) L p) 0 ∧
    θ 0 = 0 ∧ HasDerivAt θ (dz Z L p).im 0 ∧
    HasDerivAt κ (rd (ver E w) (dz Z L) p).im 0 ∧
    ∀ᶠ s in 𝓝 (0 : ℝ), A s = sl (translation φ c t θ s) (spin φ c t κ s)

theorem cartan_variation {J : E →L[ℝ] E} {φ : E × ℂ → ℝ} {v : E} {p : E × ℂ}
    {w : ℂ} {A : ℝ → Mat} (hs : ContDiff ℝ ∞ φ) (h : Equation Z (asComplex φ) p)
    (hc : CartanPath J φ v p w A) : HasDerivAt A (deformation J φ v p w) 0 := by
  obtain ⟨c,t,θ,κ,hc,hd,rfl,ht,h₀,hθ,hκ,he⟩ := hc
  have h₁ := translation_jet J v hs h hc hd ht h₀ hθ
  have h₂ := spin_jet J v hs h hc hd ht hκ
  have h₃ := slFrame.hasFDerivAt.comp_hasDerivAt 0 (h₁.prodMk h₂)
  exact h₃.congr_of_eventuallyEq he

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
