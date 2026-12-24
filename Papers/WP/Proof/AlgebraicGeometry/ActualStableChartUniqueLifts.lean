import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedInfinitesimalRigidity
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineDualLiftUnramified

/-! Geometric infinitesimal rigidity for represented comparison projections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.ThreePatchBase WP.AlgebraicGeometry.MarkedCurves
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis

open scoped DualNumber
variable {K : Type} [Field K]
local notation "D₀" => Spec (CommRingCat.of K[ε])
local notation "k₀" => Spec (CommRingCat.of K)
local notation "red" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (TrivSqZeroExt.fstHom K K K)))
local notation "pr" => Spec.algebraMap K K[ε]


variable {S T : Scheme.{0}} {g n : ℕ}
    (p : S ⟶ Spec (CommRingCat.of ℂ)) (q : T ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily S g n) (G : StableMarkedCurveFamily T g n)
    {Y : Over (pullback p q)}
    (e : (actualStableChartComparison p q F G).obj.RepresentableBy Y)

private def comparisonReadout {Z : Scheme.{0}} (u : Z ⟶ Y.left) (y : Z ⟶ S) (z : Z ⟶ T)
    (hy : u ≫ Y.hom ≫ pullback.fst p q = y) (hz : u ≫ Y.hom ≫ pullback.snd p q = z)
    (h : y ≫ p = z ≫ q) :
    cartesianStableFamily F y ⟶ cartesianStableFamily G z := by
  have ht : u ≫ Y.hom = pullback.lift y z h := by
    apply pullback.hom_ext
    · rw [Category.assoc, hy, pullback.lift_fst]
    rw [Category.assoc, hz, pullback.lift_snd]
  let d : Over.mk (pullback.lift y z h) ⟶ Y := Over.homMk u ht
  exact actualStableChartPointEquiv p q F G y z h (e.homEquiv d)


include e in
private theorem constant_chart [Mono Y.hom]
    (hu : ∀ a : D₀ ⟶ T, a ≫ q = constant a ≫ q →
      (cartesianStableFamily G a ⟶ cartesianStableFamily G (constant a)) → a = constant a)
    (s : k₀ ⟶ S) (u : D₀ ⟶ Y.left)
    (h : u ≫ Y.hom ≫ pullback.fst p q = pr ≫ s) : u = constant u := by
  let y := pr ≫ s
  let a := u ≫ Y.hom ≫ pullback.snd p q
  have hf : constant u ≫ Y.hom ≫ pullback.fst p q = y := by
    simp only [constant, Category.assoc, h]
    rw [← Category.assoc red, infinitesimal_section, Category.id_comp]
  have hg : constant u ≫ Y.hom ≫ pullback.snd p q = constant a := by
    simp only [constant, Category.assoc, a]
  have hc (w : D₀ ⟶ Y.left) :
      (w ≫ Y.hom ≫ pullback.fst p q) ≫ p = (w ≫ Y.hom ≫ pullback.snd p q) ≫ q := by
    simp only [Category.assoc, pullback.condition]
  have ha : y ≫ p = a ≫ q := by
    rw [← show u ≫ Y.hom ≫ pullback.fst p q = y from h]
    exact hc u
  have hb : y ≫ p = constant a ≫ q := by
    rw [← hf, ← hg]
    exact hc _
  let m := comparisonReadout p q F G e u y a h rfl ha
  let k := comparisonReadout p q F G e (constant u) y (constant a) hf hg hb
  have hab := hu a (ha.symm.trans hb) (inv m ≫ k)
  apply (cancel_mono Y.hom).mp
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, hf]
    exact h
  rw [Category.assoc, Category.assoc, hg]
  exact hab

include e in
/-- Comparison spaces inherit the infinitesimal rigidity of the chart. -/
theorem comparison_unique_lifts [Mono Y.hom]
    [UniversallyInjective (Y.hom ≫ pullback.fst p q)]
    (hu : ∀ (K : Type) [Field K] (a : Spec (CommRingCat.of K[ε]) ⟶ T),
      a ≫ q = constant a ≫ q →
      (cartesianStableFamily G a ⟶ cartesianStableFamily G (constant a)) → a = constant a) :
    DualTest.UniqueLifts (Y.hom ≫ pullback.fst p q) := by
  intro L _ _ s u v h k
  have hi := ((tfae_universallyInjective (Y.hom ≫ pullback.fst p q)).out 1 2).mp
    (inferInstance : UniversallyInjective (Y.hom ≫ pullback.fst p q))
  let r := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom L L L).toRingHom)
  have he : r ≫ u = r ≫ v := by
    apply hi L
    dsimp only
    rw [Category.assoc, Category.assoc, h, k]
  calc
    u = constant u := constant_chart p q F G e (hu L) s u h
    _ = constant v := congrArg (fun f => Spec.algebraMap L L[ε] ≫ f) he
    _ = v := (constant_chart p q F G e (hu L) s v k).symm

/-- Genus-zero comparison maps to the product are monomorphic for every choice
of representative and any test scheme. -/
theorem chart_product_mono (D : StableMarkedCurveFamily S 0 n)
    (C : StableMarkedCurveFamily T 0 n) (hn : 3 ≤ n)
    (E : (actualStableChartComparison p q D C).obj.RepresentableBy Y) : Mono Y.hom := by
  constructor
  intro Z u v h
  let y := u ≫ Y.hom
  let u' : Over.mk y ⟶ Y := Over.homMk u rfl
  let v' : Over.mk y ⟶ Y := Over.homMk v h.symm
  let F' := cartesianStableFamily D (pullback.fst p q)
  let G' := cartesianStableFamily C (pullback.snd p q)
  have h' : u' = v' := E.homEquiv.injective
    ((actualStableGenusZero_subsingleton (cartesianStableFamily F' y)
      (cartesianStableFamily G' y) (y ≫ pullback.fst p q ≫ p) hn).elim _ _)
  exact congrArg Over.Hom.left h'

end WP.AlgebraicGeometry.MarkedCurves.FourChart
