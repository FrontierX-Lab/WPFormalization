import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativePatchTest

/-! A vertical test determines the full complex coefficient on a fibre overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff Real ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory Set Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Variation

variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₄" => stable_succ hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => markedMetric h₄
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g (n + 1)
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (stable_succ hr))}
    {x : Model (WP.dimension g (n + 1))}
    (hx : x ∈ (source hr i).coordinates.domain)
    [Smooth ((domains (stable_succ hr)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_succ hr))
      ((domains (stable_succ hr)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "h₀" => spin_domain hr hx
local notation "J₄" => Hermitian.J d₄
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)
local notation "K₄" => prodJ J₄
local notation "φ₄" => leafLog N₄ h₀ S k
local notation "w₄" => leafWeight N₄ h₀ S k
local notation "Λ" f:max u:max => Liouville.lift Z₄ (basePair J₄ u) (asComplex f)
local notation "Δ" => Liouville.mirror ((1, Complex.I) : ℂ × ℂ)

variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ h₀ D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "δ" => Relative.Change.coord (T₄)
local notation "φ₁" => leafLog N₄ h₀ S l
local notation "A₄" => area (asComplex φ₄)
local notation "A₁" => area (asComplex φ₁)

theorem spin_patch_density (hz : z ∈ (δ).source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (v : Model d₄) (a : ℂ) :
    (a - (Λ φ₄ v) (x,z)) * A₄ (x,z) = conj (deriv (δ) z) *
      (((fderiv ℝ (F₄) (x,z) (v,a)).2 - (Λ φ₁ v) (x,(δ) z)) * A₁ (x,(δ) z)) := by
  let T := T₄
  let c := deriv (δ) z
  let d := fderiv ℝ T.F (x,z) (v,a)
  have he : fderiv ℝ T.F (x,z) (v,a) = (v,d.2) := Prod.ext (T.tangent hz _) rfl
  let X := (a - (Λ φ₄ v) (x,z)) * A₄ (x,z)
  let Y' := (d.2 - (Λ φ₁ v) (x,(δ) z)) * A₁ (x,(δ) z)
  have ht (b : ℂ) : (conj b * X).im = (conj b * (conj c * Y')).im := by
    have hh := fibre_total_pull h₀ S k l hz ho (v,a) (ver (Model d₄) b)
    have hc : fderiv ℂ T.coord z b = b * c := by
      rw [← mul_one b,← smul_eq_mul,map_smul,smul_eq_mul,smul_eq_mul,mul_one]
      rfl
    rw [T.fibre z hz,T.normal hz,he,hc,
      spin_patch_test hr hx S k hz.1 ho,spin_patch_test hr hx S l (T.coord.map_source hz).1
        (fibre_on_overlap h₀ S k l hz ho),map_mul,mul_assoc] at hh
    exact (div_left_inj' Real.pi_pos.ne').mp (neg_inj.mp hh)
  change X = conj c * Y'
  apply Complex.ext
  · have hh := ht Complex.I
    simp only [Complex.conj_I,neg_mul,Complex.neg_im,Complex.I_mul_im,neg_inj] at hh
    exact hh
  simpa using ht 1

theorem spin_patch_lift (hz : z ∈ (δ).source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (v : Model d₄) :
    (fderiv ℝ (F₄) (x,z) (v,(Λ φ₄ v) (x,z))).2 = (Λ φ₁ v) (x,(δ) z) := by
  have ha : AnalyticAt ℂ (δ) z := DifferentiableOn.analyticAt
    (fun w hw => ((T₄).hol w hw).differentiableWithinAt) ((δ).open_source.mem_nhds hz)
  have hn := Uniformization.deriv_ne_zero_of_injOn ha ((δ).open_source.mem_nhds hz) (δ).injOn
  have he := spin_patch_density hr hx S k l hz ho v ((Λ φ₄ v) (x,z))
  rw [sub_self,zero_mul,eq_comm,mul_eq_zero] at he
  have hconj : conj (deriv (δ) z) ≠ 0 := by simpa using hn
  exact sub_eq_zero.mp ((mul_eq_zero.mp (he.resolve_left hconj)).resolve_right (area_ne _ _))

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
