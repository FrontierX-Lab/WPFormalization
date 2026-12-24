import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.C0Crossing
import Papers.WP.Proof.Topology.Annulus.LoopCircleEmbedding
import Papers.WP.Proof.Topology.PlanarJordan

noncomputable section JordanSingleCrossingParity

/-! A genuine simple loop cannot cross a Jordan separator exactly once.
The two local sides are tested in the entire chart supplied by CrossAt. -/

set_option autoImplicit false

open Set Metric

namespace WP.V5.Local.ConformalWitness.IntersectionCandidate

open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive

variable {X : Type} [TopologicalSpace X]

private theorem punctured_trace_preconnected (g : ClosedLoop X) (hg : g.Simple)
    {p : X} (hp : p ∈ g.trace) : IsPreconnected (g.trace \ {p}) := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e := WP.Critical.ShortConfiguration.loopCircleHomeomorphAddCircle
  let G : AddCircle (1 : ℝ) → X := g.circleMap ∘ e.symm
  have hG : Continuous G := g.circleMap.continuous.comp e.symm.continuous
  have hInj : Function.Injective G := (circleMap_injective_of_simple g hg).comp e.symm.injective
  have hRange : range G = g.trace := by
    change range (g.circleMap ∘ e.symm) = range g.map
    rw [e.symm.surjective.range_comp]
    exact Set.ext (by
      intro x
      constructor
      · rintro ⟨z, rfl⟩
        induction z using Quot.ind with
        | _ t => exact ⟨t, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨Quot.mk loopCircleEndpoint t, rfl⟩)
  obtain ⟨z, hz⟩ := hRange.symm ▸ hp
  let a : ℝ := AddCircle.equivIco (1 : ℝ) 0 z
  have ha : (a : AddCircle (1 : ℝ)) = z := AddCircle.coe_equivIco
  let c := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
  have hs : IsPreconnected c.source := isPreconnected_Ioo
  have hc : IsPreconnected c.target := by
    rw [← c.image_source_eq_target]
    exact hs.image _ c.continuousOn
  have hTarget : c.target = {z}ᶜ := by
    change {(a : AddCircle (1 : ℝ))}ᶜ = {z}ᶜ
    rw [ha]
  have hIm : G '' c.target = g.trace \ {p} := by
    rw [hTarget, ← hRange]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨mem_range_self _, ?_⟩
      rw [mem_singleton_iff, ← hz, hInj.eq_iff]
      exact hw
    · rintro ⟨⟨w, rfl⟩, hw⟩
      refine ⟨w, ?_, rfl⟩
      intro hn
      apply hw
      exact (congrArg G (mem_singleton_iff.mp hn)).trans hz
  rw [← hIm]
  exact hc.image _ hG.continuousOn

/-- A transverse local chart meets both genuine separating sides,
whenever both sides accumulate at the crossing point. -/
theorem crossAt_meets_both_sides {C D : Set X} {p : X}
    (hc : CrossAt C D p) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hDisj : Disjoint U V)
    (hSides : Cᶜ = U ∪ V) (hUp : p ∈ closure U) (hVp : p ∈ closure V) :
    (U ∩ (D \ {p})).Nonempty ∧ (V ∩ (D \ {p})).Nonempty := by
  obtain ⟨e, hp, he, hAxes⟩ := hc
  obtain ⟨r, hr, hrBall⟩ := Metric.isOpen_iff.mp e.open_target ((0 : ℝ), (0 : ℝ))
    (by simpa only [he] using e.map_source hp)
  let left := Ioo (-r) r
  let north := left ×ˢ Ioo 0 r
  let south := left ×ˢ Ioo (-r) 0
  let W := e.source ∩ e ⁻¹' ball (0 : ℝ × ℝ) r
  let P := e.symm '' north
  let M := e.symm '' south
  have hBall : left ×ˢ left = ball (0 : ℝ × ℝ) r := by
    change left ×ˢ left = ball ((0 : ℝ), (0 : ℝ)) r
    simpa only [left, Real.ball_zero_eq_Ioo] using (ball_prod_same (0 : ℝ) (0 : ℝ) r)
  have hNorth : north ⊆ ball (0 : ℝ × ℝ) r := by
    rw [← hBall]
    intro x hx
    exact ⟨hx.1, ⟨(neg_lt_zero.mpr hr).trans hx.2.1, hx.2.2⟩⟩
  have hSouth : south ⊆ ball (0 : ℝ × ℝ) r := by
    rw [← hBall]
    intro x hx
    exact ⟨hx.1, ⟨hx.2.1, hx.2.2.trans hr⟩⟩
  have hPconn : IsPreconnected P :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (e.symm.continuousOn.mono (hNorth.trans hrBall))
  have hMconn : IsPreconnected M :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (e.symm.continuousOn.mono (hSouth.trans hrBall))
  have hpW : p ∈ W := by
    refine ⟨hp, ?_⟩
    change e p ∈ ball (0 : ℝ × ℝ) r
    rw [he]
    exact mem_ball_self hr
  have hWOpen : IsOpen W := e.isOpen_inter_preimage isOpen_ball
  have hCover : W \ C = P ∪ M := by
    ext x
    constructor
    · rintro ⟨⟨hxe, hxball⟩, hx⟩
      have hxpair : e x ∈ left ×ˢ left := hBall.symm ▸ hxball
      have hne : (e x).2 ≠ 0 := fun hz => hx ((hAxes x hxe).1.mpr hz)
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exact Or.inr ⟨e x, ⟨hxpair.1, hxpair.2.1, hneg⟩, e.left_inv hxe⟩
      · exact Or.inl ⟨e x, ⟨hxpair.1, hpos, hxpair.2.2⟩, e.left_inv hxe⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · have hzt := hrBall (hNorth hz)
        refine ⟨⟨e.symm.map_source hzt, ?_⟩, fun hf => ?_⟩
        · simpa only [mem_preimage, e.right_inv hzt] using hNorth hz
        · exact hz.2.1.ne' (by simpa only [e.right_inv hzt] using
            (hAxes _ (e.symm.map_source hzt)).1.mp hf)
      · have hzt := hrBall (hSouth hz)
        refine ⟨⟨e.symm.map_source hzt, ?_⟩, fun hf => ?_⟩
        · simpa only [mem_preimage, e.right_inv hzt] using hSouth hz
        · exact hz.2.2.ne (by simpa only [e.right_inv hzt] using
            (hAxes _ (e.symm.map_source hzt)).1.mp hf)
  have hPart : P ∪ M ⊆ U ∪ V := by
    rw [← hCover, ← hSides]
    exact fun _ hx => hx.2
  have hPoint (z : ℝ × ℝ) (hz : z ∈ ball (0 : ℝ × ℝ) r)
      (hz1 : z.1 = 0) (hz2 : z.2 ≠ 0) : e.symm z ∈ D \ {p} := by
    have hzt := hrBall hz
    have hzn : z ≠ (0, 0) := fun heq => hz2 (congrArg Prod.snd heq)
    refine ⟨(hAxes _ (e.symm.map_source hzt)).2.mpr (by rwa [e.right_inv hzt]), ?_⟩
    intro hs
    rw [mem_singleton_iff] at hs
    exact hzn ((e.right_inv hzt).symm.trans ((congrArg e hs).trans he))
  have hPn : (0, r / 2) ∈ north := ⟨⟨by linarith, hr⟩, ⟨by linarith, by linarith⟩⟩
  have hMs : (0, -(r / 2)) ∈ south := ⟨⟨by linarith, hr⟩, ⟨by linarith, by linarith⟩⟩
  have hPmeet : (P ∩ (D \ {p})).Nonempty :=
    ⟨_, ⟨_, hPn, rfl⟩, hPoint _ (hNorth hPn) rfl (by dsimp; linarith)⟩
  have hMmeet : (M ∩ (D \ {p})).Nonempty :=
    ⟨_, ⟨_, hMs, rfl⟩, hPoint _ (hSouth hMs) rfl (by dsimp; linarith)⟩
  have meets (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
      (hABCover : P ∪ M ⊆ A ∪ B) (hBCover : B ⊆ Cᶜ)
      (hpB : p ∈ closure B) : (B ∩ (D \ {p})).Nonempty := by
    by_contra hNo
    have hSubset (T : Set X) (hT : IsPreconnected T) (hTCover : T ⊆ P ∪ M)
        (hMeetT : (T ∩ (D \ {p})).Nonempty) : T ⊆ A := by
      rcases hT.subset_or_subset hA hB hAB (hTCover.trans hABCover) with ha | hb
      · exact ha
      · obtain ⟨y, hy, hz⟩ := hMeetT
        exact False.elim (hNo ⟨y, hb hy, hz⟩)
    obtain ⟨q, hqW, hqB⟩ := mem_closure_iff.mp hpB W hWOpen hpW
    have hq : q ∈ P ∪ M := hCover ▸ ⟨hqW, hBCover hqB⟩
    have hqA := union_subset (hSubset P hPconn subset_union_left hPmeet)
      (hSubset M hMconn subset_union_right hMmeet) hq
    exact Set.disjoint_left.mp hAB hqA hqB
  refine ⟨meets V U hV hU hDisj.symm ?_ ?_ hUp,
    meets U V hU hV hDisj hPart ?_ hVp⟩
  · simpa only [union_comm V U] using hPart
  · rw [hSides]
    exact subset_union_left
  · rw [hSides]
    exact subset_union_right

/-- A loop with the original simple circle parametrization cannot cross a
genuine Jordan separator in only one transverse intersection. -/
theorem no_single_crossing_of_jordan_sides
    (f g : ClosedLoop X) (hg : g.Simple) {p : X}
    (hMeet : f.trace ∩ g.trace = {p}) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hDisj : Disjoint U V)
    (hSides : f.traceᶜ = U ∪ V) (hUp : p ∈ closure U) (hVp : p ∈ closure V) :
    ¬ CrossAt f.trace g.trace p := by
  intro hc
  have hp : p ∈ f.trace ∩ g.trace := hMeet.symm ▸ mem_singleton p
  have hZ : g.trace \ {p} ⊆ U ∪ V := by
    rw [← hSides]
    intro x hx hxf
    exact hx.2 (hMeet ▸ ⟨hxf, hx.1⟩)
  have hConn := punctured_trace_preconnected g hg hp.2
  obtain ⟨⟨x, hxU, hx⟩, ⟨y, hyV, hy⟩⟩ :=
    crossAt_meets_both_sides hc hU hV hDisj hSides hUp hVp
  rcases hConn.subset_or_subset hU hV hDisj hZ with h | h
  · exact Set.disjoint_left.mp hDisj (h hy) hyV
  · exact Set.disjoint_left.mp hDisj hxU (h hx)

end WP.V5.Local.ConformalWitness.IntersectionCandidate

end JordanSingleCrossingParity

noncomputable section PlanarJordanCrossingParity

/-! The two actual sides of a planar loop, obtained by straightening its
original circle parametrization with the verified Jordan theorem. -/

set_option autoImplicit false

open Metric Set

namespace WP.V5.Local.ConformalWitness.IntersectionCandidate

open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive WP.Topology.PlanarJordanBridge

private theorem planar_jordan_sides (f : ClosedLoop ℂ) (hf : f.Simple) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ f.traceᶜ = U ∪ V ∧
      ∀ p ∈ f.trace, p ∈ closure U ∧ p ∈ closure V := by
  obtain ⟨e, he⟩ := WP.Topology.PlanarJordan.extend_circle (sphereMap f) (sphereMap_injective f hf)
  let C := sphere (0 : ℂ) 1
  let D := ball (0 : ℂ) 1
  let E := (closedBall (0 : ℂ) 1)ᶜ
  have hTrace : e '' C = f.trace := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, ht, htz⟩ := circleParam_surjOn (mem_univ (⟨z, hz⟩ : C))
      refine ⟨⟨t, ht⟩, ?_⟩
      rw [← sphereMap_circleParam f ⟨t, ht⟩]
      exact (congrArg (sphereMap f) htz).trans (he ⟨z, hz⟩).symm
    · rintro ⟨t, rfl⟩
      refine ⟨(circleParam t.val).val, (circleParam t.val).property, ?_⟩
      exact (he (circleParam t.val)).trans (sphereMap_circleParam f t)
  have hSides : Cᶜ = D ∪ E := by
    ext z
    simp only [C, D, E, mem_compl_iff, mem_union, mem_sphere, mem_ball, mem_closedBall, not_le]
    exact ne_iff_lt_or_gt
  refine ⟨e '' D, e '' E, e.isOpenMap _ isOpen_ball, e.isOpenMap _
    isClosed_closedBall.isOpen_compl, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro y ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    obtain rfl := e.injective heq
    exact hv (ball_subset_closedBall hu)
  · rw [← hTrace, ← e.image_compl, hSides, image_union]
  · intro p hp
    obtain ⟨z, hz, rfl⟩ : p ∈ e '' C := hTrace.symm ▸ hp
    have hIn : z ∈ closure D := by
      change z ∈ closure (ball (0 : ℂ) 1)
      rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
      exact sphere_subset_closedBall hz
    have hOut : z ∈ closure E := by
      apply frontier_subset_closure
      change z ∈ frontier ((closedBall (0 : ℂ) 1)ᶜ)
      rw [frontier_compl, frontier_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
      exact hz
    rw [← e.image_closure, ← e.image_closure]
    exact ⟨⟨z, hIn, rfl⟩, ⟨z, hOut, rfl⟩⟩

/-- On the actual plane a simple closed loop has no unique transverse
intersection with another simple closed loop. -/
theorem planar_simple_loops_not_single_crossing (f g : ClosedLoop ℂ)
    (hf : f.Simple) (hg : g.Simple) : ¬ SingleCrossing f g := by
  rintro ⟨p, he, ht⟩
  have hp : p ∈ f.trace := (he.symm ▸ mem_singleton p : p ∈ f.trace ∩ g.trace).1
  obtain ⟨U, V, hU, hV, hD, hS, hF⟩ := planar_jordan_sides f hf
  exact no_single_crossing_of_jordan_sides f g hg he hU hV hD hS (hF p hp).1 (hF p hp).2 ht

end WP.V5.Local.ConformalWitness.IntersectionCandidate

end PlanarJordanCrossingParity
