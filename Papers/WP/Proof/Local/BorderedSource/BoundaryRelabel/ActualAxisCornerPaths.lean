import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTwoArcCornerLoop
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeodesicWaveSelection

/-! The consecutive target segment and the chosen old cuff subarc form a
simple original lifted corner, with its literal closing deck over the period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function unitInterval
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.ConformalWitness.RootedGeodesics
open WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift

variable {R : CofiniteSurfaceGroup}

/-- The original oriented axis subarc reparametrized to the unit interval. -/
def actualOriginalAffinePath (f : ℝ → ℍ) (h : Continuous f) (s t : ℝ) :
    Path (f s) (f t) where
  toFun u := f (s+u.val*(t-s))
  continuous_toFun := h.comp (continuous_const.add
    (continuous_subtype_val.mul continuous_const))
  source' := by simp
  target' := by simp

private theorem affine_phase_mem_closed (s t : ℝ) (u : I) :
    s+u.val*(t-s) ∈ uIcc s t := by
  rcases le_total s t with h | h
  · rw [uIcc_of_le h]
    exact ⟨by nlinarith [mul_nonneg u.property.1 (sub_nonneg.mpr h)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr h)]⟩
  · rw [uIcc_comm,uIcc_of_le h]
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr h)],
      by nlinarith [mul_nonneg u.property.1 (sub_nonneg.mpr h)]⟩

private theorem original_simple_axis_injOn_short (a : ActualSimpleOriginalCurve R.val)
    (s t : ℝ) (hShort : |t - s| < a.val.period) :
    InjOn (projection R.val ∘ a.val.axis) (uIcc s t) := by
  have hPeriod : Periodic (projection R.val ∘ a.val.axis) a.val.period := by
    intro u
    change projection R.val (a.val.axis (u+a.val.period)) = projection R.val (a.val.axis u)
    rw [← a.val.translates]
    exact projection_smul R.val a.val.deck _
  intro x hx y hy hEq
  let v := min s t
  have hSpan : max s t - v = |t-s| := by
    rcases le_total s t with h | h
    · simp only [v,min_eq_left h,max_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [show v = t from min_eq_right h,max_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  have hx' : x-v ∈ Icc 0 a.val.period :=
    ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩
  have hy' : y-v ∈ Icc 0 a.val.period :=
    ⟨sub_nonneg.mpr hy.1,by linarith [hy.2]⟩
  have h' : (projection R.val ∘ a.val.axis) (v+(x-v)) =
      (projection R.val ∘ a.val.axis) (v+(y-v)) := by simpa using hEq
  rcases periodic_shift_closed_fibers a.val.period_pos hPeriod a.property v _ _ hx' hy' h'
    with he | he | he
  · linarith
  · linarith [he.2,hy.2]
  · linarith [he.1,hx.2]

local notation "π₀" => projection R.val

/-- The actual original corner is formed from the literal first target
segment and a deck translate of the second cuff segment. -/
theorem exists_actual_two_axis_corner_loop_of_disjoint_arms
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : ActualSimpleOriginalCurve R.val) (s t u v : ℝ)
    (hst : s < t) (hShort : t < s + b.val.period)
    (huv : 0 < |v - u|) (hSmall : |v - u| < a.val.period)
    (hJoin : π₀ (a.val.axis u) = π₀ (b.val.axis t))
    (hClose : π₀ (a.val.axis v) = π₀ (b.val.axis s))
    (hAway : Disjoint ((π₀ ∘ b.val.axis) '' Ioo s t) ((π₀ ∘ a.val.axis) '' uIcc u v)) :
    ∃ (δ : l.group) (F : C(I,ℍ)) (d : l.group)
      (hEnd : F 1 = (d : SL(2, ℝ)) • F 0),
      (WP.Geometry.HyperbolicModel.SubgroupLoops.projectedLoop l.group F d hEnd).Simple ∧
      (∀ z : I, z.val ≤ 1/2 → F z = b.val.axis (s+2*z.val*(t-s))) ∧
      (∀ z : I, 1/2 ≤ z.val →
        F z = (δ : SL(2, ℝ)) • a.val.axis (u+(2*z.val-1)*(v-u))) ∧
      (δ : SL(2, ℝ)) • a.val.axis u = b.val.axis t := by
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let e := WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l
  have hAlign' : π (a.val.axis u) = π (b.val.axis t) := e.injective hJoin
  obtain ⟨δ,hAlign⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff
    l.group _ _).mp hAlign'
  let f : ℝ → ℍ := fun x => (δ : SL(2, ℝ)) • a.val.axis x
  have hf : Continuous f := continuous_const.smul a.val.isometry.continuous
  let P := actualOriginalAffinePath b.val.axis b.val.isometry.continuous s t
  let Q := (actualOriginalAffinePath f hf u v).cast hAlign.symm rfl
  have hProj (z : ℝ) : π₀ (f z) = π₀ (a.val.axis z) := by
    change π₀ ((δ : SL(2, ℝ)) • a.val.axis z) = _
    rw [← lift_action (Deck R.val) l δ]
    exact projection_smul R.val (l.equivalence δ) _
  have hP (z : I) : P z = b.val.axis (s+z.val*(t-s)) := rfl
  have hQ (z : I) : Q z = f (u+z.val*(v-u)) := rfl
  have hιP : Injective (π ∘ P) := by
    intro x y h
    have hInj := original_simple_axis_injOn_short b s t
      (by rw [abs_of_pos (sub_pos.mpr hst)]; linarith)
    have he := hInj (affine_phase_mem_closed s t x) (affine_phase_mem_closed s t y)
      (congrArg e h)
    apply Subtype.ext
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (show (x.val-y.val)*(t-s) = 0 by linarith [he])).resolve_right
      (sub_ne_zero.mpr hst.ne'))
  have hιQ : Injective (π ∘ Q) := by
    intro x y h
    have he : π₀ (f (u+x.val*(v-u))) = π₀ (f (u+y.val*(v-u))) := congrArg e h
    rw [hProj,hProj] at he
    have hInj := original_simple_axis_injOn_short a u v hSmall
    have heq := hInj (affine_phase_mem_closed u v x) (affine_phase_mem_closed u v y) he
    apply Subtype.ext
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (show (x.val-y.val)*(v-u) = 0 by linarith [heq])).resolve_right
      (abs_pos.mp huv))
  have hEndProj : π (f v) = π (b.val.axis s) := e.injective ((hProj v).trans hClose)
  have hMeet (x : WP.Geometry.HyperbolicModel.OrbitSurface l.group)
      (hx : x ∈ range (π ∘ P)) (hy : x ∈ range (π ∘ Q)) :
      x = π (b.val.axis s) ∨ x = π (b.val.axis t) := by
    obtain ⟨p,rfl⟩ := hx
    obtain ⟨q,hq⟩ := hy
    rcases eq_or_lt_of_le p.property.1 with hp | hp
    · have h0 : p = 0 := Subtype.ext hp.symm
      exact Or.inl (by rw [h0]; exact congrArg π P.source)
    rcases eq_or_lt_of_le p.property.2 with hp' | hp'
    · have h1 : p = 1 := Subtype.ext hp'
      exact Or.inr (by rw [h1]; exact congrArg π P.target)
    exfalso
    have hParam : s+p.val*(t-s) ∈ Ioo s t :=
      ⟨by nlinarith [mul_pos hp (sub_pos.mpr hst)],
       by nlinarith [mul_pos (sub_pos.mpr hp') (sub_pos.mpr hst)]⟩
    have he : π₀ (f (u+q.val*(v-u))) = π₀ (b.val.axis (s+p.val*(t-s))) :=
      congrArg e hq
    rw [hProj] at he
    have hHit : π₀ (b.val.axis (s+p.val*(t-s))) ∈ (π₀ ∘ a.val.axis) '' uIcc u v :=
      ⟨_,affine_phase_mem_closed u v q,he⟩
    exact Set.disjoint_left.mp hAway ⟨_,hParam,rfl⟩ hHit
  let F : C(I,ℍ) := ⟨P.trans Q,(P.trans Q).continuous⟩
  obtain ⟨d,hD,hSimple⟩ := exists_actual_simple_projected_corner_loop l.group P Q
    hEndProj hιP hιQ hMeet
  refine ⟨δ,F,d,hD,hSimple,?_,?_,hAlign⟩
  · intro z hz
    change (P.trans Q) z = _
    rw [Path.trans_apply,dite_eq_left hz]
    rfl
  · intro z hz
    rcases eq_or_lt_of_le hz with he | he
    · change (P.trans Q) z = _
      rw [Path.trans_apply,dite_eq_left he.ge]
      change b.val.axis (s+2*z.val*(t-s)) = f (u+(2*z.val-1)*(v-u))
      rw [← he, show s+2*(1/2 : ℝ)*(t-s) = t by ring,
        show u+(2*(1/2 : ℝ)-1)*(v-u) = u by ring]
      exact hAlign.symm
    · change (P.trans Q) z = _
      rw [Path.trans_apply,dite_eq_right he.not_ge]
      rfl

/-- In the consecutive case the target interior avoids the complete first
cuff, so it avoids whichever literal cuff subarc closes the corner. -/
theorem exists_actual_two_axis_corner_loop
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : ActualSimpleOriginalCurve R.val) (s t u v : ℝ)
    (hst : s < t) (hShort : t < s + b.val.period)
    (huv : 0 < |v - u|) (hSmall : |v - u| < a.val.period)
    (hJoin : π₀ (a.val.axis u) = π₀ (b.val.axis t))
    (hClose : π₀ (a.val.axis v) = π₀ (b.val.axis s))
    (hAway : Disjoint ((π₀ ∘ b.val.axis) '' Ioo s t) (curveTrace a.val)) :
    ∃ (δ : l.group) (F : C(I,ℍ)) (d : l.group)
      (hEnd : F 1 = (d : SL(2, ℝ)) • F 0),
      (WP.Geometry.HyperbolicModel.SubgroupLoops.projectedLoop l.group F d hEnd).Simple ∧
      (∀ z : I, z.val ≤ 1/2 → F z = b.val.axis (s+2*z.val*(t-s))) ∧
      (∀ z : I, 1/2 ≤ z.val →
        F z = (δ : SL(2, ℝ)) • a.val.axis (u+(2*z.val-1)*(v-u))) ∧
      (δ : SL(2, ℝ)) • a.val.axis u = b.val.axis t := by
  apply exists_actual_two_axis_corner_loop_of_disjoint_arms l a b s t u v
    hst hShort huv hSmall hJoin hClose
  have hSub : (π₀ ∘ a.val.axis) '' uIcc u v ⊆ curveTrace a.val := by
    rintro x ⟨w,_,hw⟩
    exact ⟨a.val.axis w,mem_range_self _,hw⟩
  exact hAway.mono_right hSub

end WP.V5.BoundaryRelabelProposal
