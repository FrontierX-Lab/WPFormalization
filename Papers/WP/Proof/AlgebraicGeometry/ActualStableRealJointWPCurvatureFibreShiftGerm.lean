import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvatureFibreShiftMixed

/-! Translate mixed Hessian products using only smooth germs on the punctured disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Several

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Sphere.Universal
variable {qₙ : ℕ}
local notation "h₄" => stable_count qₙ
local notation "h₅" => stable_count (qₙ + 1)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 (qₙ + 4)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (stable_count qₙ))}
    {x y : Model (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains (stable_count qₙ) i).coordinates.domain)
    [Smooth ((domains (stable_count qₙ)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_count qₙ)) ((domains (stable_count qₙ)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog (markedSphereMetric h₄) hx S k
local notation "w₄" => leafWeight (markedSphereMetric h₄) hx S k


variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "L₁" => Patch.sheet (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H₁" => Patch.familyPoint (S.patch l) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "w₁" => leafWeight (markedSphereMetric h₄) hx S l
local notation "φ₁" => leafLog (markedSphereMetric h₄) hx S l

open Relative

theorem shift_local (σ : Model d₄ → ℂ) (ha : AnalyticAt ℂ σ x) (h₀ : σ x = 0)
    {b d : B → ℝ} (hb : ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ b p)
    (hd : ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ d p) (u v : Model d₄) :
    twoTwo (hessian K (b ∘ Slice.shift σ)) (hessian K (d ∘ Slice.shift σ))
      (hor u) (hor v) A₄ B₄ (x, z) =
      twoTwo (hessian K b) (hessian K d) (hor u) (hor v) A₄ B₄ (x, z) := by
  let T := fourth_shift σ ha h₀
  have hF : T.F (x, z) = (x, z) := T.fibre z (Set.mem_univ _)
  have hs := T.smooth z (Set.mem_univ _)
  have ht := hs.self_of_nhds.continuousAt.tendsto
  rw [hF] at ht
  obtain ⟨b', hb', eb⟩ := extend_germ hb
  obtain ⟨d', hd', ed⟩ := extend_germ hd
  have h {f : B → ℝ} (hf : ContDiff ℝ ∞ f) :
      ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ (f ∘ T.F) p :=
    hs.mono fun p hp => hf.contDiffAt.comp p hp
  obtain ⟨a, ha', ea⟩ := extend_germ (h hb')
  obtain ⟨c, hc', ec⟩ := extend_germ (h hd')
  have e₁ : a =ᶠ[𝓝 (x, z)] b ∘ Slice.shift σ := ea.trans (eb.comp_tendsto ht)
  have e₂ : c =ᶠ[𝓝 (x, z)] d ∘ Slice.shift σ := ec.trans (ed.comp_tendsto ht)
  have he := shift_mixed σ ha h₀ ha' hb' hc' hd' ec ea u v
  simp only [twoTwo, total_germ e₁, total_germ e₂, total_germ eb, total_germ ed] at he
  exact he

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
