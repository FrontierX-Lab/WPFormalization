import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMeasuredFamily

/-! Extend the geometric family from stable indices to the domain of the interface.
At an excluded index the extension is the ring of functions on the empty index set,
with zero integral. The stable branch retains the full ring and actual pairing. -/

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

open MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows


private def outsideRange (g n : ℕ) (_ : ¬ WP.Stable g n) : DMClasses.{0} g n where
  Carrier := Empty → ℝ
  psi _ := 0
  kappa₁ := 0
  wpClass := 0
  integral := 0
  wolpert := by rw [smul_zero]
  dimension_vanish _ _ _ := rfl

def CuspRepresentatives : Prop :=
  ∀ g n (hs : WP.Stable g n), ∃ w : FormTwo hs, Nonempty (CuspLaw hs w)

open Classical in
def jointClasses (h : CuspRepresentatives) (g n : ℕ) : DMClasses.{0} g n :=
  if hs : WP.Stable g n then
    classesFromCusp hs (h g n hs).choose (h g n hs).choose_spec.some
  else outsideRange g n hs

theorem jointClasses_atlas (h : CuspRepresentatives) : OnJointAtlas (jointClasses h) := by
  intro g n hs
  exact ⟨_, _, dite_eq_left hs⟩

theorem jointClasses_outside (h : CuspRepresentatives) (hu : ¬ WP.Stable g n)
    (m : ℕ) (d : Fin n → ℕ) : mixedIntegral (jointClasses h g n) m d = 0 := by
  rw [jointClasses,dite_eq_right hu]
  rfl

include hr in
theorem classes_independent (D E : ∀ g n, DMClasses.{0} g n)
    (h : OnJointAtlas D) (k : OnJointAtlas E) : D g n = E g n := by
  obtain ⟨w,c,e⟩ := h g n hr
  obtain ⟨v,b,f⟩ := k g n hr
  exact e.trans ((classesFromCusp_eq hr w v c b).trans f.symm)

theorem representatives_of_measures
    {M : ∀ _g n : ℕ, (Fin n → ℝ) → Type} [∀ g n L, MeasurableSpace (M g n L)]
    (μ : ∀ g n L, Measure (M g n L))
    (h : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n), (∀ i, 0 ≤ L i) →
      ChartApproximation hs (μ g n L) L) : CuspRepresentatives := by
  intro g n hs
  obtain ⟨_, _, w, c, _⟩ := h g n 0 hs (fun _ => le_rfl)
  exact ⟨w, ⟨c⟩⟩


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
