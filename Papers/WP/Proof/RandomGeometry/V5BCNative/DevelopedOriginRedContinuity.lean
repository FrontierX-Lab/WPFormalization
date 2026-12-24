import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedBoundary

/-! Continuity of the physical red contour, including its cusp abscissas. -/

noncomputable section
set_option autoImplicit false
open Filter Set
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem continuous_originCircleHeight (M : SL(2,ℝ)) : Continuous (originCircleHeight M) := by
  unfold originCircleHeight
  fun_prop

/-- The physical red height is continuous over the whole development.
On any horizontal compact window, every competing bisector above a
positive threshold has a representative in one finite family. -/
theorem continuous_originRedHeight (P : SL(2,ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) :
    Continuous (originRedHeight Γ P) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_order.mpr
  let R (a : Γ) := originCircleHeight (inFrame P (a:SL(2,ℝ)))
  have hR (a : Γ) : Continuous (R a) := continuous_originCircleHeight _
  have hEach (a : Γ) (y : ℝ) : R a y ≤ originRedHeight Γ P y :=
    originCircleHeight_le_originRedHeight Γ P p hp hForm a y
  refine ⟨?_,?_⟩
  · intro l hl
    have hSome : ∃ a : Γ, l < R a x := by
      by_contra! hNone
      have hUpper : ∀ v ∈ range (fun a => R a x), v ≤ l := by
        rintro _ ⟨a,rfl⟩
        exact hNone a
      exact hl.not_ge (csSup_le (range_nonempty fun a => R a x) hUpper)
    obtain ⟨a,ha⟩ := hSome
    have hNear : ∀ᶠ y in 𝓝 x, l < R a y :=
      (isOpen_lt continuous_const (hR a)).mem_nhds ha
    exact hNear.mono (fun y hy => hy.trans_le (hEach a y))
  · intro u hu
    let b := (originRedHeight Γ P x+u)/2
    have hNonneg := originRedHeight_nonnegative Γ P p hp hForm x
    have hPos : 0 < b := by dsimp [b]; linarith only [hNonneg,hu]
    have hb : originRedHeight Γ P x < b := by dsimp [b]; linarith only [hu]
    have hbu : b < u := by dsimp [b]; linarith only [hu]
    obtain ⟨F,hF⟩ := actual_origin_circles_finite_on_window Γ P p hp hForm (x-1) (x+1) b hPos
    have hSmall : ∀ᶠ y in 𝓝 x, ∀ a ∈ F, R a y < b := F.eventually_all.mpr
      (fun a _ => (isOpen_lt (hR a) continuous_const).mem_nhds ((hEach a x).trans_lt hb))
    have hWindow : ∀ᶠ y in 𝓝 x, y ∈ Icc (x-1) (x+1) := mem_of_superset
      (Ioo_mem_nhds (by linarith) (by linarith)) Ioo_subset_Icc_self
    filter_upwards [hSmall,hWindow] with y hy hyI
    apply lt_of_le_of_lt _ hbu
    apply csSup_le (range_nonempty fun a => R a y)
    rintro _ ⟨a,rfl⟩
    by_contra! hBad
    obtain ⟨d,hd,he⟩ := hF y hyI a hBad
    change R d y = R a y at he
    apply hBad.not_ge
    rw [←he]
    exact (hy d hd).le

open Common WP.V5.Brownian.BC.Geometry in
/-- The actual strict finite WP red bottom is continuous in its original
width-one root-anchored horizontal coordinate. -/
theorem continuous_finiteOriginRedBoundaryHeight (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) :
    Continuous (originRedHeight R.cusps.lift.group (finiteOriginUnitFrame t R)) := by
  let : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
  let : IsCancelSMul R.cusps.lift.group ℍ := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  exact continuous_originRedHeight R.cusps.lift.group (finiteOriginUnitFrame t R) p hp hForm

end WP.V5.Brownian.BC
