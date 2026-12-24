import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSimpleBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSlidingFormula

/-! Build each translated test directly from a germ for the ratio at its own moving root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

variable {a v : ℂ} {m f g h w Ω r : ℂ → ℝ} {R P S : ℝ} {b : ℂ → ℂ} {positive : Bool}

def AtValue (h : ℂ → ℝ) (a v : ℂ) : Prop :=
  ∃ b : ℂ → ℂ, AnalyticAt ℂ b a ∧ b a ≠ 0 ∧ b a = v ∧
    ∀ᶠ z in 𝓝 a, h z = Real.log (Complex.normSq (b z))

theorem AtValue.of_pair (m : ℂ → ℝ) {u : ℂ → ℂ}
    (hb : AnalyticAt ℂ b a) (hn : b a ≠ 0) (hu : AnalyticAt ℂ u a) (ht : u a ≠ 0)
    (he : b a / u a = v)
    (hf : ∀ᶠ z in 𝓝 a, f z = m z + Real.log (Complex.normSq (b z)))
    (hg : ∀ᶠ z in 𝓝 a, g z = m z + Real.log (Complex.normSq (u z))) :
    AtValue (f - g) a v := by
  refine ⟨b / u,hb.div hu ht,div_ne_zero hn ht,he,?_⟩
  filter_upwards [hf,hg,hb.continuousAt.eventually_ne hn,hu.continuousAt.eventually_ne ht]
    with z hf' hg' hb' hu'
  rw [Pi.sub_apply,hf',hg',add_sub_add_left_eq_sub,Pi.div_apply,Complex.normSq_div,
    Real.log_div (Complex.normSq_pos.mpr hb').ne' (Complex.normSq_pos.mpr hu').ne']

theorem AtValue.disk (hv : AtValue h a v) (hp : 0 < P) :
    ∃ B : Disk v, B.radius ≤ P ∧
      ∀ z ∈ closedBall (0 : ℂ) B.radius, h (a + z) = Real.log (Complex.normSq (B.unit z)) := by
  obtain ⟨b,hb,hn,he,hv⟩ := hv
  let q := fun z : ℂ => b (a + z)
  have hq : AnalyticAt ℂ q 0 :=
    hb.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero a)
  have he' : q 0 = b a := by simp [q]
  have hd : Tendsto (fun z : ℂ => a + z) (𝓝 0) (𝓝 a) := by
    have hh : Continuous (fun z : ℂ => a + z) := continuous_const.add continuous_id
    simpa only [add_zero] using hh.tendsto 0
  obtain ⟨R,hR,hU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hq.eventually_analyticAt.and ((hq.continuousAt.eventually_ne (he' ▸ hn : q 0 ≠ 0)).and
      (hd.eventually hv)))
  have hl := closedBall_subset_closedBall (x := (0 : ℂ)) (min_le_left R P)
  exact ⟨⟨min R P,lt_min hR hp,q,fun _ hz => (hU (hl hz)).1,fun _ hz => (hU (hl hz)).2.1,
    he'.trans he⟩,min_le_right _ _,fun _ hz => (hU (hl hz)).2.2⟩

def Recorded (positive : Bool) (w m f h : ℂ → ℝ) (a v : ℂ) : Prop :=
  AtValue h a v ∧ ∃ P S : ℝ, Branch positive w m f a P S ∧
    ∀ z ∈ closedBall a P, HarmonicAt h z

theorem Recorded.choose (hr : Recorded positive w m f h a v) :
    ∃ B : Disk v, (∀ z ∈ closedBall (0 : ℂ) B.radius, w (a + z) = 1 ∧
        h (a + z) = Real.log (Complex.normSq (B.unit z))) ∧
      ∃ P S : ℝ, B.radius ≤ P ∧ Branch positive w m f a P S ∧
        ∀ z ∈ closedBall a P, HarmonicAt h z := by
  obtain ⟨hv,P,S,hb,hh⟩ := hr
  obtain ⟨B,hB,he⟩ := hv.disk hb.inner
  refine ⟨B,?_,P,S,hB,hb,hh⟩
  intro z hz
  have ht : a + z ∈ closedBall a P := by
    simpa [mem_closedBall,dist_eq_norm] using closedBall_subset_closedBall hB hz
  exact ⟨(hb.full _ ht).self_of_nhds,he z hz⟩

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
