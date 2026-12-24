import Papers.WP.Proof.External.Classical.ActualChartMultiplication
import Papers.WP.Proof.External.Classical.ActualPowerChartReadout

/-! Homogenization of actual chart functions by global sections. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


open WP.Geometry.ModuleHomSheaf.LineFrame

variable {T : Scheme.{0}} {L : T.Modules} {U : T.Opens}
    (e : (lineDual L).over U ≅ (unit T).over U)

local notation "P" => powerStep L
local notation "N" => lineStep L

/-- The ordinary ratio of a section against the local denominator. -/
def chartRatio (y : lineDual L ⟶ unit T) : Γ(T, U) :=
  unitSectionEquiv T (unit T) U (e.inv ≫ y.over U)

theorem chartRatio_one (p : lineDual L ⟶ unit T) (hp : p.over U = e.hom) :
    chartRatio e p = 1 := by
  rw [chartRatio, hp, e.inv_hom_id]
  rfl

theorem chartStep_mul (A : T.Modules) (y : lineDual L ⟶ unit T) (x : Γ(A, U)) :
    chartStep e A (Scheme.Modules.Hom.app (mulSection y A) U x) = chartRatio e y • x := by
  refine (congrArg (chartStep e A) (mulSection_apply y A U x)).trans ?_
  refine (chartStep_apply e A _).trans ?_
  let a := (unitSectionEquiv T A U).symm x
  let f : Γ(T, U) →ₗ[Γ(T, U)] Γ(A, U) := (a.val.app (op (Over.mk (𝟙 U)))).hom
  have h : f (1 : Γ(T, U)) = x := (unitSectionEquiv T A U).apply_symm_apply x
  change f (chartRatio e y) = _
  have ht : f (chartRatio e y) = chartRatio e y • f (1 : Γ(T, U)) := by
    refine Eq.trans ?_ (f.map_smul (chartRatio e y) (1 : Γ(T, U)))
    exact congrArg f (mul_one (chartRatio e y)).symm
  rw [ht, h]

theorem chartValue_mul (A : T.Modules) (y : lineDual L ⟶ unit T)
    (n : ℕ) (x : Γ((P n).obj A, ⊤)) :
    chartValue e A (n + 1) (Scheme.Modules.Hom.app ((P n).map (mulSection y A)) ⊤ x) =
      chartRatio e y • chartValue e A n x := by
  exact (congrArg (chartStep e A) (chartValue_map e (mulSection y A) n x)).trans
    (chartStep_mul e A y _)

def chartImage (n : ℕ) : AddSubgroup Γ(T, U) := (chartValue e (unit T) n).range

theorem chartImage_mul (y : lineDual L ⟶ unit T) (n : ℕ) (x : Γ(T, U))
    (hx : x ∈ chartImage e n) : chartRatio e y * x ∈ chartImage e (n + 1) := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨Scheme.Modules.Hom.app ((P n).map (mulSection y (unit T))) ⊤ z,
    chartValue_mul e (unit T) y n z⟩

/-- Every chart function is the ratio of a homogeneous global section
by a power of the given nonvanishing section. -/
theorem homogenize_chart (p : lineDual L ⟶ unit T) (hp : p.over U = e.hom)
    (hG : Subring.closure (Set.range (chartRatio e)) = ⊤) (x : Γ(T, U)) :
    ∃ n, x ∈ chartImage e n := by
  refine homogenize_affine_ring (chartImage e) ?_ _ hG ?_ ?_ x
  · intro n z hz
    have h := chartImage_mul e p n z hz
    rw [chartRatio_one e p hp, one_mul] at h
    exact h
  · exact ⟨(1 : Γ(T, ⊤)), map_one (T.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom⟩
  · rintro _ ⟨y, rfl⟩
    exact chartImage_mul e y

end WP.NefFoundations.NativeCuts
