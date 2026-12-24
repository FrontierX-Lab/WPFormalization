import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalOverlapSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalPointFactors
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalLanding

/-! The determinant comparison at a pair of actual smooth curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable Retained.Valuation
open ComplexEtale ComplexEtale.Forget Pieces Clutch.Contract
open Filter
open scoped _root_.Topology
local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Normal
variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}

open SmoothingDensity
variable (X : DetFrames P) (Y₀ : DetFrames Q) (hr : 2 < 2 * g + n)
    (F : Projection H Q P) {S : Q.Pairs} {R : P.Pairs}
    {a : Arrow S} {z : Model e} (hz : z ∈ (diagram S).overlap a)
    (G : F.ComparisonGerm R a z)

set_option quotPrecheck false
local notation "z₁" => a.branch.change z
local notation "A" => Q.curve a.i z
local notation "B" => Q.curve a.j z₁
local notation "p" => F.onChart a.i z
local notation "q" => F.onChart a.j z₁
local notation "D" => P.curve (F.onIndex a.i) p
local notation "E" => P.curve (F.onIndex a.j) q
local notation "U" => (Q a.i).coordinates.point z
local notation "V" => (Q a.j).coordinates.point z₁
local notation "u" => (P (F.onIndex a.i)).coordinates.point p
local notation "v" => (P (F.onIndex a.j)).coordinates.point q
local notation "L" => (F a.i).chart.span
local notation "M" => (F a.j).chart.span
local notation "c" => (F a.i).point z
local notation "d₀" => (F a.j).point z₁
local notation "C" => (S a.i a.j).span
local notation "N" => (F.pair R a).span
local notation "t" => G.route.path z
local notation "π₀" => (A).prestable.projection
set_option maxHeartbeats 2100000 in
-- Identify each triple and each cotangent frame on the Cartesian fibre of the source arrow.
include hr hz in
theorem overlap_formula (b : Functions F X Y₀)
    (h₁ : (U) (IsLocalRing.closedPoint ℂ) ∈ good (Q.family a.i).family)
    (h₂ : (V) (IsLocalRing.closedPoint ℂ) ∈ good (Q.family a.j).family) :
    detFactor S Y₀ a.i a.j (a.branch.point z) * ((b a.i).f z).val =
      detFactor R X (F.onIndex a.i) (F.onIndex a.j) (t ≫ G.v) *
        factor S a.i a.j 0 (a.branch.point z) * ((b a.j).f z₁).val := by
  have hx := a.branch.source hz
  have hy := a.branch.target (a.branch.change.map_source hz)
  obtain ⟨α,hα⟩ := exists_iso_of_point (R := S) hx hy (a.branch.left z hz)
    (a.branch.right z hz)
  obtain ⟨β,hβ⟩ := exists_iso_of_point (R := R) G.source G.target G.left G.right
  obtain ⟨h,l,c₁,r₁,hl,b₁⟩ := landing F X Y₀ b a.i z hx h₁
  obtain ⟨k,r,c₂,r₂,hr',b₂⟩ := landing F X Y₀ b a.j z₁ hy h₂
  have he := overlap_square F hz G l r hl hr' α β hα hβ
  have hb := gauge_comparison 0 h k hr (asFamilyIso α) (asFamilyIso β)
    (pulledFrame (Q.family a.i).family U 0 ((Q a.i).frames 0))
    (pulledFrame (Q.family a.j).family V 0 ((Q a.j).frames 0))
    l r ((Y₀ a.i).read U) ((Y₀ a.j).read V)
    ((X (F.onIndex a.i)).read u) ((X (F.onIndex a.j)).read v) r₁ r₂ he
  rw [b₁,b₂,mark_factor hx hy α hα,det_factor hx hy α hα,det_factor G.source G.target β hβ]
  exact congrArg Units.val (mul_inv_eq_iff_eq_mul.mp hb)

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
