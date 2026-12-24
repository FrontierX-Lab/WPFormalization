import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeodesicStraighteningIntersection
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCurveIntersectionDescent

/-! Arc surgeries can count intersections using the different actual
lifts of the target, even when the chosen period shares a target subarc. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.ConformalWitness.RootedGeodesics WP.V5.Local.ParabolicCut

/-- Two lifts of the same actual simple projected axis are equal whenever
they have a common point in the original covering plane. -/
theorem original_simple_axis_lift_lines_eq_of_meet {Γ : SurfaceGroup}
    (b : ActualSimpleOriginalCurve Γ) (d e : Deck Γ) {z : ℍ}
    (hz₀ : z ∈ (fun x : ℍ => (d : PSL2) • x) '' range b.val.axis)
    (hz₁ : z ∈ (fun x : ℍ => (e : PSL2) • x) '' range b.val.axis) :
    (fun x : ℍ => (d : PSL2) • x) '' range b.val.axis =
      (fun x : ℍ => (e : PSL2) • x) '' range b.val.axis := by
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := hz₀
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := hz₁
  have hProj : (projection Γ ∘ b.val.axis) u = (projection Γ ∘ b.val.axis) v :=
    (projection_smul Γ d (b.val.axis u)).symm.trans
      ((congrArg (projection Γ) (hu.trans hv.symm)).trans (projection_smul Γ e (b.val.axis v)))
  have hPer (t : ℝ) : (projection Γ ∘ b.val.axis) (t+b.val.period) =
      (projection Γ ∘ b.val.axis) t := by
    change projection Γ (b.val.axis (t+b.val.period)) = projection Γ (b.val.axis t)
    rw [←b.val.translates]
    exact projection_smul Γ b.val.deck (b.val.axis t)
  obtain ⟨k,hk⟩ := (periodic_eq_iff b.val.period_pos hPer b.property u v).mp hProj
  have hShift (t : ℝ) : (b.val.deck : PSL2)^k • b.val.axis t =
      b.val.axis (t+(k : ℤ)*b.val.period) :=
    psl_zpow_smul_axis (b.val.deck : PSL2) b.val.axis b.val.period b.val.translates k t
  have hD : d = e*b.val.deck^k := by
    let : IsCancelSMul (Deck Γ) ℍ :=
      WP.V5.Stage1.CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    apply IsCancelSMul.right_cancel d (e*b.val.deck^k) (b.val.axis u)
    change (d : PSL2) • b.val.axis u = ((e : PSL2)*(b.val.deck : PSL2)^k) • b.val.axis u
    rw [mul_smul,hShift,←hk]
    exact hu.trans hv.symm
  rw [hD]
  ext z'
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    refine ⟨b.val.axis (t+(k : ℤ)*b.val.period),mem_range_self _,?_⟩
    change (e : PSL2) • b.val.axis (t+(k : ℤ)*b.val.period) =
      ((e : PSL2)*(b.val.deck : PSL2)^k) • b.val.axis t
    rw [mul_smul,hShift]
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    refine ⟨b.val.axis (t-(k : ℤ)*b.val.period),mem_range_self _,?_⟩
    change ((e : PSL2)*(b.val.deck : PSL2)^k) • b.val.axis (t-(k : ℤ)*b.val.period) =
      (e : PSL2) • b.val.axis t
    rw [mul_smul,hShift,sub_add_cancel]

/-- Count the intersections of the actual tightened geodesics from one
fundamental path piece. Allow one exceptional target lift for an entire
shared subarc, and count the remaining hits by their original projected
points. -/
theorem actual_geodesic_intersection_count_le_of_lift_line_cover {Γ : SurfaceGroup}
    (a b : ActualSimpleOriginalCurve Γ) (hne : curveTrace a.val ≠ curveTrace b.val)
    (G : C(ℝ,ℍ)) (hG : ∀ t, G (t+1) = (a.val.deck : PSL2) • G t) (u₀ : ℝ)
    (K : Finset (OrbitSurface Γ)) (L₀ : Set ℍ)
    (hSimple : InjOn (projection Γ) (G '' Ioc u₀ (u₀+1)))
    (hCover : ∀ L ∈ actualLiftLinesMeetingLoopPeriod b.val G u₀, L ≠ L₀ →
      ∀ z ∈ L ∩ G '' Ioc u₀ (u₀+1), projection Γ z ∈ K) :
    actualCurveTraceIntersectionCount a b ≤ K.card+1 := by
  classical
  let U := G '' Ioc u₀ (u₀+1)
  let S := ↥(actualLiftLinesMeetingLoopPeriod b.val G u₀)
  have hHit (L : S) : ∃ z, z ∈ L.val ∩ U := by
    obtain ⟨_,_,h⟩ := L.property
    exact h
  choose z hz using hHit
  let label (L : S) : Option (↑K : Type) := if h : L.val = L₀ then none else
    some ⟨projection Γ (z L),hCover L.val L.property h (z L) (hz L)⟩
  have hInject : Injective label := by
    intro L M h
    by_cases hL : L.val = L₀
    · by_cases hM : M.val = L₀
      · exact Subtype.ext (hL.trans hM.symm)
      · simp only [label,dite_eq_left hL,dite_eq_right hM,reduceCtorEq] at h
    · by_cases hM : M.val = L₀
      · simp only [label,dite_eq_right hL,dite_eq_left hM,reduceCtorEq] at h
      · let x : (↑K : Type) := ⟨projection Γ (z L),hCover L.val L.property hL (z L) (hz L)⟩
        let y : (↑K : Type) := ⟨projection Γ (z M),hCover M.val M.property hM (z M) (hz M)⟩
        have hxy : some x = some y := by
          simpa only [label,dite_eq_right hL,dite_eq_right hM] using h
        have hp : projection Γ (z L) = projection Γ (z M) :=
          congrArg (fun w : (↑K : Type) => w.val) (Option.some.inj hxy)
        have he : z L = z M := hSimple (hz L).2 (hz M).2 hp
        obtain ⟨d,hd,_⟩ := L.property
        obtain ⟨e,he',_⟩ := M.property
        apply Subtype.ext
        rw [hd,he']
        exact original_simple_axis_lift_lines_eq_of_meet b d e
          (hd ▸ (hz L).1) (he.symm ▸ (he' ▸ (hz M).1))
  obtain ⟨f⟩ := actual_geodesic_intersections_embed_in_period_lift_lines a.val b.val hne G hG u₀
  have hCard := Nat.card_le_card_of_injective (label ∘ f) (hInject.comp f.injective)
  simpa only [actualCurveTraceIntersectionCount,hne,ite_false,Nat.card_eq_fintype_card,
    Fintype.card_option,Fintype.card_coe] using hCard

end WP.V5.BoundaryRelabelProposal
