import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointRealization

/-! The same geometric data give both original interfaces. The comparison of the
actual WP measures, the forgetful geometry, and the sorted DVV identities remain inputs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open WP.External MeasureTheory

variable (M : ∀ _g n : ℕ, (Fin n → ℝ) → Type) [∀ g n L, MeasurableSpace (M g n L)]
    (μ : ∀ g n L, Measure (M g n L))
    (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n), (∀ i, 0 ≤ L i) →
      ChartApproximation hs (μ g n L) L)
    (f : ∀ g n, WP.Stable g n → LogForgetful g n) (s : SortedDVV)

def theoryFromMeasures : WP.PsiTheory :=
  jointTheory _ (jointClasses_atlas (representatives_of_measures μ h)) f s

def geometryFromMeasures (P : WP.PsiTheory) : WeilPeterssonGeometry.{0,0} P :=
  let hc := jointClasses_atlas (representatives_of_measures μ h)
  geometryOfCharts (intersection _ hc f s P) hc M μ h

theorem theoryFromMeasures_psi :
    (theoryFromMeasures M μ h f s).psi = geometricPsi := rfl

theorem geometryFromMeasures_atlas (P : WP.PsiTheory) :
    OnJointAtlas (geometryFromMeasures M μ h f s P).classes :=
  jointClasses_atlas (representatives_of_measures μ h)

theorem geometryFromMeasures_classes (P Q : WP.PsiTheory) :
    (geometryFromMeasures M μ h f s P).classes =
      (geometryFromMeasures M μ h f s Q).classes := rfl

theorem geometryFromMeasures_mixed (P : WP.PsiTheory) (m : ℕ) (d : Fin n → ℕ) :
    mixedIntegral ((geometryFromMeasures M μ h f s P).classes g n) m d = actualMixed hr m d :=
  mixed_identity hr _ (geometryFromMeasures_atlas M μ h f s P) m d

theorem geometryFromMeasures_volume (P : WP.PsiTheory) (g n : ℕ) (L : Fin n → ℝ) :
    wpVolume (geometryFromMeasures M μ h f s P) g n L = (μ g n L Set.univ).toReal := rfl


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
