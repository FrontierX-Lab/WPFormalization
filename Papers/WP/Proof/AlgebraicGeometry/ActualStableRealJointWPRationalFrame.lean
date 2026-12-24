import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAnalyticComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionClassification
import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroTrinionFieldClassification
import Papers.WP.Proof.Geometry.Node.ActualProjectiveLineRationalPoints

/-! Normalize the first three actual marked points of a smooth genus-zero curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre WP.Geometry.Prestable
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.NonzeroProjectiveLine
variable {n : ℕ} (hr : 2 < 2 * 0 + n) (C : StableMarkedCurveFamily G₀ 0 n)
variable [Smooth C.prestable.projection]

namespace Sphere


def three : Fin 3 ↪ Fin n := Fin.castLEEmb (by omega)

def frame : MarkedFamilyIso C.prestable.projection (lineStructureMorphism ℂ)
    (fun i => C.prestable.marks (three hr i)) (specialPoint ℂ) := by
  let _ : Smooth (𝟙 _ ≫ C.prestable.projection) := by rw [Category.id_comp]; infer_instance
  have hd := RationalGluing.smooth_open_dimension C (𝟙 _)
  rw [Category.id_comp] at hd
  let F := actualStableSelectedMarks (three hr) C
    (actualSelectedThreeStable (𝟙 G₀) (three hr) C
      (actualMarkedIrreducibleFibres_of_smooth (𝟙 G₀) C))
  let H : PointedRationalStableFamily G₀ 3 :=
    ⟨F.prestable, actualStableTrinion_geometricComponentStable (𝟙 G₀) F⟩
  exact (actualGenusZeroTrinionOverField_markedIso_unique ℂ H).default

abbrev A := CommRingCat.of (Polynomial ℂ)
def chart (b : Bool) : Spec A ⟶ C.prestable.curve :=
  linePolynomialChart ℂ b ≫ (frame hr C).iso.inv

instance (b : Bool) : IsOpenImmersion (chart hr C b) := by unfold chart; infer_instance

theorem chart_ground (b : Bool) : chart hr C b ≫ C.prestable.projection =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))) := by
  have eq : (frame hr C).iso.inv ≫ C.prestable.projection = lineStructureMorphism ℂ :=
    (frame hr C).symm.hom_over
  rw [chart, Category.assoc, eq, linePolynomialChart_ground]

def ev (z : ℂ) : Point (Spec A) :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval z : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom)

theorem ev_ground (z : ℂ) :
    ev z ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))) = 𝟙 _ := by
  rw [ev, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact Polynomial.aeval_C z r

def loc (b : Bool) (z : ℂ) : Surface hr C :=
  ⟨ev z ≫ chart hr C b, by rw [Category.assoc, chart_ground, ev_ground]⟩

theorem loc_apply (b : Bool) (z : ℂ) :
    (loc hr C b z).point ≫ (frame hr C).iso.hom = ev z ≫ linePolynomialChart ℂ b := by
  simp [loc, chart]

theorem loc_injective (b : Bool) : Function.Injective (loc hr C b) := by
  intro z w h
  have e : ev z = ev w := (cancel_mono (chart hr C b)).mp (congrArg Surface.point h)
  unfold ev at e
  have k := ConcreteCategory.congr_hom (Spec.map_injective e) Polynomial.X
  change Polynomial.aeval z Polynomial.X = Polynomial.aeval w Polynomial.X at k
  simpa only [Polynomial.aeval_X] using k

end Sphere

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
