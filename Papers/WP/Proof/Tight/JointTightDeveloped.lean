import Papers.WP.Proof.Local.TightFillingCover
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.CutTree.WallDeckAction
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity
import Papers.WP.Proof.Geometry.ConvexGeodesicBoundaryCrossing
import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.StraightenedLiftCrossing

/-! A line minimizing between every two lifted points of the filling
cover is embedded upstairs. A second minimizing line through the same
point cannot meet it again after development. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut.TightFill
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Stage1.CoherentLift WP.V5.Stage1.FirstExteriorArc
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local.ConformalWitness.IntersectionCandidate

variable {Λ Δ : SurfaceGroup} (M : Cover Λ Δ)

def Short (f : ℝ → ℍ) : Prop :=
  ∀ s t : ℝ, ∀ u : Deck Λ, M.deck u = 1 → |s - t| ≤ dist (f s) ((u : PSL2) • f t)

variable {M} {f g : ℝ → ℍ}

theorem Short.bound (h : Short M f) (s t : ℝ) (z : ℍ)
    (hz : M.develop z = M.develop (f t)) : |s - t| ≤ dist (f s) z := by
  obtain ⟨u,hu,he⟩ := M.fibre _ _ hz.symm
  rw [← he]
  exact h s t u hu

theorem Short.injective (h : Short M f) : Injective (M.develop ∘ f) := by
  intro s t hst
  have hb := h.bound s t _ hst
  rw [dist_self] at hb
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hb)

theorem Short.move (h : Short M f) (d : Deck Λ) :
    Short M (fun s => (d : PSL2) • f s) := by
  intro s t u hu
  have he := h s t (d⁻¹ * u * d) (by rw [map_mul, map_mul, map_inv, hu]; group)
  rw [← (isometry_smul ℍ (d : PSL2)).dist_eq] at he
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_inv_smul] using he

theorem Short.germ (h : Short M f) (hf : Isometry f) (hd : IsLocalHomeomorph M.develop)
    (p : ℍ) (hp : p ∈ range f) :
    ∀ᶠ x in 𝓝 p, M.develop x ∈ range (M.develop ∘ f) ↔ x ∈ range f := by
  obtain ⟨s,rfl⟩ := hp
  obtain ⟨e,he,heq⟩ := hd (f s)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds he)
  filter_upwards [Metric.ball_mem_nhds (f s) hr] with x hx
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t,e.injOn (hball ?_) (hball hx) ?_⟩
    · rw [Metric.mem_ball, dist_comm, hf.dist_eq, Real.dist_eq]
      exact (h.bound s t x ht.symm).trans_lt (by rwa [dist_comm])
    rw [← heq]
    exact ht
  rintro ⟨t,rfl⟩
  exact ⟨t,rfl⟩

theorem line_between (hf : Isometry f) {p q x : ℍ} (hp : p ∈ range f) (hq : q ∈ range f)
    (he : dist p x + dist x q = dist p q) : x ∈ range f := by
  obtain ⟨P,hP⟩ := exists_frame_range f hf
  rw [hP] at hp hq ⊢
  have hc := (convex_singleton (𝕜 := ℝ) (0 : ℝ)).affine_preimage
    (boundaryAxisAffine P).toAffineMap
  apply (boundaryAxisAffine_zero_iff P x).mp
  exact hc.segment_subset (x := klein p) (y := klein q)
    ((boundaryAxisAffine_zero_iff P p).mpr hp) ((boundaryAxisAffine_zero_iff P q).mpr hq)
    (metric_between_mem_klein_segment _ _ _ he)

theorem Short.meet (hf : Isometry f) (hg : Isometry g)
    (h : Short M f) (h' : Short M g)
    (s t : ℝ) (he : f s = g t) (u v : ℝ) (huv : M.develop (f u) = M.develop (g v))
    (hu : u ≠ s) : range f = range g := by
  have hs : |s - u| = |t - v| := by
    have h₁ := h.bound s u _ huv.symm
    have h₂ := h'.bound t v _ huv
    rw [he, hg.dist_eq, Real.dist_eq] at h₁
    rw [← he, hf.dist_eq, Real.dist_eq] at h₂
    exact le_antisymm h₁ h₂
  let r := 2 * s - u
  have h₁ : |r - s| + |s - u| = |r - u| := by
    rw [show r - s = s - u by unfold r; ring, show r - u = 2 * (s - u) by unfold r; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), two_mul]
  have heq : dist (f r) (f s) + dist (f s) (g v) = dist (f r) (g v) := by
    refine le_antisymm ?_ (dist_triangle _ _ _)
    rw [hf.dist_eq, he, hg.dist_eq, Real.dist_eq, Real.dist_eq, ← hs, h₁]
    exact h.bound r u _ huv.symm
  obtain ⟨c,hc,hc₁,hc₂,_⟩ := kleinSegment_isometric_line (f r) (g v)
  have hmid := line_between hc hc₁ hc₂ heq
  have hne : f r ≠ f s := hf.injective.ne (by
    intro heq
    apply hu
    unfold r at heq
    linarith)
  have hfc := line_range_eq_of_two_points f c hf hc hne (mem_range_self _) (mem_range_self _)
    hc₁ hmid
  rw [hfc]
  have hn : g t ≠ g v := hg.injective.ne (by
    intro he
    rw [he, sub_self, abs_zero] at hs
    exact hu (sub_eq_zero.mp (abs_eq_zero.mp hs)).symm)
  exact line_range_eq_of_two_points c g hc hg hn (he ▸ hmid) hc₂
    (mem_range_self _) (mem_range_self _)

theorem Short.cross (hf : Isometry f) (hg : Isometry g)
    (h : Short M f) (h' : Short M g) (hd : IsLocalHomeomorph M.develop)
    (hne : range f ≠ range g) (p : ℍ) (hp : p ∈ range f ∩ range g) :
    range (M.develop ∘ f) ∩ range (M.develop ∘ g) = {M.develop p} ∧
    CrossAt (range (M.develop ∘ f)) (range (M.develop ∘ g)) (M.develop p) := by
  have hs (z : ℍ) (hz : z ∈ range f ∩ range g) : z = p := by
    by_contra hn
    exact hne (line_range_eq_of_two_points f g hf hg hn hz.1 hp.1 hz.2 hp.2)
  have hc : CrossAt (range f) (range g) p := by
    obtain ⟨P,hP⟩ := exists_frame_range f hf
    obtain ⟨Q,hQ⟩ := exists_frame_range g hg
    rw [hP,hQ] at hp hs ⊢
    exact kleinGeodesic_crossAt P Q p hp hs
  refine ⟨?_,?_⟩
  · obtain ⟨s,hs⟩ := hp.1
    obtain ⟨t,ht⟩ := hp.2
    ext z
    constructor
    · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      by_cases hu' : u = s
      · exact mem_singleton_iff.mpr
          (hu.symm.trans (congrArg M.develop ((congrArg f hu').trans hs)))
      exact (hne (Short.meet hf hg h h' s t (hs.trans ht.symm) u v (hu.trans hv.symm) hu')).elim
    rintro rfl
    exact ⟨⟨s,congrArg M.develop hs⟩,⟨t,congrArg M.develop ht⟩⟩
  have H := (h.germ hf hd p hp.1).and (h'.germ hg hd p hp.2)
  obtain ⟨O,hO,hOpen,ho⟩ := mem_nhds_iff.mp H
  exact crossAt_project_local_germs hd p hc O hOpen ho (fun _ hx => hO hx)

theorem developed_inter_unique (a b : PSLAxis Λ) (h : Short M a.axis) (h' : Short M b.axis)
    (hd : IsLocalHomeomorph M.develop) (d : Deck Λ)
    (hne : range a.axis ≠ (fun x : ℍ => (d : PSL2) • x) '' range b.axis)
    (p : ℍ) (hp : p ∈ range a.axis ∩ (fun x : ℍ => (d : PSL2) • x) '' range b.axis) :
    let F := range (M.develop ∘ a.axis)
    let G := (fun x : ℍ => (M.deck d : PSL2) • x) '' range (M.develop ∘ b.axis)
    F ∩ G = {M.develop p} ∧ CrossAt F G (M.develop p) := by
  let g := fun s => (d : PSL2) • b.axis s
  have hg : Isometry g := (isometry_smul ℍ (d : PSL2)).comp b.isometry
  have he : range g = (fun x : ℍ => (d : PSL2) • x) '' range b.axis := by
    rw [← range_comp]
    rfl
  have he' : range (M.develop ∘ g) =
      (fun x : ℍ => (M.deck d : PSL2) • x) '' range (M.develop ∘ b.axis) := by
    rw [← range_comp]
    exact congrArg range (funext fun s => M.equivariant d (b.axis s))
  rw [← he] at hne hp
  dsimp only
  rw [← he']
  exact Short.cross a.isometry hg h (h'.move d) hd hne p hp

end WP.V5.GenuineChildCut.TightFill
end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut.TightFill
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Stage1.CoherentLift WP.V5.Stage1.FirstExteriorArc
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.V5.Local.BasedCarrier

variable {Λ Δ : SurfaceGroup} (M : Cover Λ Δ)

def pathLine (a : PSLAxis Λ) : C(ℝ, ℍ) :=
  ⟨fun t => M.develop (a.axis (t * a.period)),
    M.develop.continuous.comp (a.isometry.continuous.comp (continuous_id.mul continuous_const))⟩

theorem pathLine_range (a : PSLAxis Λ) :
    range (pathLine M a) = range (M.develop ∘ a.axis) := by
  ext p
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s * a.period,rfl⟩
  rintro ⟨s,rfl⟩
  refine ⟨s / a.period, ?_⟩
  change M.develop (a.axis (s / a.period * a.period)) = _
  rw [div_mul_cancel₀ _ a.period_pos.ne']
  rfl

theorem pathLine_injective (a : PSLAxis Λ) (h : Short M a.axis) :
    Injective (pathLine M a) := by
  intro t s hts
  have he : t * a.period = s * a.period := h.injective hts
  exact mul_right_cancel₀ a.period_pos.ne' he

theorem pathLine_step (a : PSLAxis Λ) (s : ℝ) :
    pathLine M a (s + 1) = (M.deck a.deck : PSL2) • pathLine M a s := by
  change M.develop (a.axis ((s + 1) * a.period)) =
    (M.deck a.deck : PSL2) • M.develop (a.axis (s * a.period))
  rw [add_mul, one_mul, ← a.translates, M.equivariant]

theorem pathLine_unaligned (a b : PSLAxis Λ) (A B : PSLAxis Δ)
    (hA : M.deck a.deck = A.deck) (hB : M.deck b.deck = B.deck)
    (p : ℍ) (h : range (pathLine M a) ∩ range (pathLine M b) = {p}) :
    ¬ (B.deck = A.deck ∨ B.deck = A.deck⁻¹) := by
  intro hn
  have hh : p ∈ range (pathLine M a) ∩ range (pathLine M b) := by rw [h]; exact mem_singleton _
  obtain ⟨s,hs⟩ := hh.1
  obtain ⟨t,ht⟩ := hh.2
  have h₁ : (A.deck : PSL2) • p ∈ range (pathLine M a) :=
    ⟨s + 1,by rw [pathLine_step,hA,hs]⟩
  have h₂ : (A.deck : PSL2) • p ∈ range (pathLine M b) := by
    rcases hn with hn|hn
    · exact ⟨t+1,by rw [pathLine_step,hB,hn,ht]⟩
    refine ⟨t - 1,?_⟩
    have hstep := pathLine_step M b (t - 1)
    rw [sub_add_cancel,ht,hB,hn,Subgroup.coe_inv] at hstep
    rw [hstep,smul_inv_smul]
  have he : (A.deck : PSL2) • p = p := by
    apply mem_singleton_iff.mp
    rw [← h]
    exact ⟨h₁,h₂⟩
  let _ := WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree
    Δ.val.group Δ.property.2
  have hne : A.deck = 1 := IsCancelSMul.right_cancel _ _ p (he.trans (one_smul _ _).symm)
  exact A.primitive 1 2 le_rfl (by rw [one_pow,hne])

theorem line_lift {l : SL2Lift (Deck Δ)} (A : PSLAxis Δ) (x : l.group)
    (he : l.equivalence x = A.deck) :
    2 < |Matrix.trace (x : SL(2, ℝ)).val| ∧
      ∀ e : l.group, ∀ k : ℕ, 2 ≤ k → e ^ k ≠ x := by
  have hx : (QuotientGroup.mk (x : SL(2, ℝ)) : PSL2) = (A.deck : PSL2) :=
    (l.projects x).trans (congrArg Subtype.val he)
  have h := (isAxial_mk_iff _).mp (hx.symm ▸ (show IsAxial (A.deck : PSL2) from
    ⟨A.axis,A.isometry,A.period,A.period_pos,A.translates⟩))
  refine ⟨h, ?_⟩
  intro e k hk hpow
  apply A.primitive (l.equivalence e) k hk
  rw [← map_pow,hpow,he]

theorem lift_period {l : SL2Lift (Deck Δ)} (A : PSLAxis Δ) (x : l.group)
    (he : l.equivalence x = A.deck) (p : ℍ) : (x : SL(2, ℝ)) • p = (A.deck : PSL2) • p := by
  rw [← he, lift_action]

def alignedLine (A : PSLAxis Δ) : C(ℝ, ℍ) :=
  ⟨fun t => A.axis (t * A.period), A.isometry.continuous.comp
    (continuous_id.mul continuous_const)⟩

theorem alignedLine_step (A : PSLAxis Δ) (s : ℝ) :
    alignedLine A (s + 1) = (A.deck : PSL2) • alignedLine A s := by
  change A.axis ((s + 1) * A.period) = (A.deck : PSL2) • A.axis (s * A.period)
  rw [add_mul, one_mul, A.translates]

theorem alignedLine_injective (A : PSLAxis Δ) : Injective (alignedLine A) := by
  intro t s hts
  have he : t * A.period = s * A.period := A.isometry.injective hts
  exact mul_right_cancel₀ A.period_pos.ne' he

set_option maxHeartbeats 1300000 in
-- Apply endpoint parity in the same lift as the two target geodesics.
theorem cross_forces_meeting (a b : PSLAxis Λ) (A B : PSLAxis Δ)
    (hA : M.deck a.deck = A.deck) (hB : M.deck b.deck = B.deck)
    (ha : Short M a.axis) (hb : Short M b.axis)
    (p : ℍ) (h : range (pathLine M a) ∩ range (pathLine M b) = {p})
    (hc : CrossAt (range (pathLine M a)) (range (pathLine M b)) p) :
    (range A.axis ∩ range B.axis).Nonempty := by
  let l := classicalLift (Deck Δ) Δ.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Δ) Δ.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Δ) Δ.property.2
  let x := l.equivalence.symm A.deck
  let y := l.equivalence.symm B.deck
  have hx : l.equivalence x = A.deck := l.equivalence.apply_symm_apply _
  have hy : l.equivalence y = B.deck := l.equivalence.apply_symm_apply _
  obtain ⟨hx',hel⟩ := line_lift (l := l) A x hx
  obtain ⟨hy',her⟩ := line_lift (l := l) B y hy
  have hg (t) : pathLine M a (t + 1) = (x : SL(2, ℝ)) • pathLine M a t := by
    rw [pathLine_step, hA, lift_period (l := l) A x hx]
  have hh (t) : pathLine M b (t + 1) = (y : SL(2, ℝ)) • pathLine M b t := by
    rw [pathLine_step, hB, lift_period (l := l) B y hy]
  let P := endpointFrame l.group x y 1 hx' hy'
  have hn : ¬ (1 * y * 1⁻¹ = x ∨ 1 * y * 1⁻¹ = x⁻¹) := by
    intro hn
    apply pathLine_unaligned M a b A B hA hB p h
    simp only [one_mul, inv_one, mul_one] at hn
    rw [← hx, ← hy]
    exact hn.imp (congrArg _) (fun h => by rw [h,map_inv])
  have h0 : (axisCurve P 0).im ≠ 0 := fun h =>
    hn (aligned_primitive_of_shared_ideal_endpoint l.group x y 1 hx' hy' hel her (Or.inl h))
  have h1 : (axisCurve P 1).im ≠ 0 := fun h =>
    hn (aligned_primitive_of_shared_ideal_endpoint l.group x y 1 hx' hy' hel her (Or.inr h))
  have halt : (axisCurve P 0).im * (axisCurve P 1).im < 0 := by
    apply periodic_lifts_alternate_of_single_crossing x y (1 : SL(2, ℝ)) hx' hy'
      (pathLine M a) (pathLine M b) hg hh (pathLine_injective M a ha)
      (pathLine_injective M b hb) p _ _ h0 h1
    · simpa using h
    simpa using hc
  have hX (t) : alignedLine A (t + 1) = (x : SL(2, ℝ)) • alignedLine A t := by
    rw [alignedLine_step, lift_period (l := l) A x hx]
  have hY (t) : alignedLine B (t + 1) = (y : SL(2, ℝ)) • alignedLine B t := by
    rw [alignedLine_step, lift_period (l := l) B y hy]
  obtain ⟨s,t,hm⟩ := periodic_curves_cross x y hx' hy' (alignedLine A) (alignedLine B)
    hX hY (alignedLine_injective A) P halt
  have hm' : alignedLine A s = alignedLine B t := by
    have h' := congrArg (fun z : ℍ => conjugator x hx' • z) hm
    simpa only [normalizedCurve, P, endpointFrame, Subgroup.coe_one, mul_smul,
      one_smul, smul_inv_smul] using h'
  exact ⟨_, ⟨s * A.period, rfl⟩, ⟨t * B.period, hm'.symm⟩⟩

theorem transfer_meeting (a b : PSLAxis Λ) (A B : PSLAxis Δ)
    (hA : M.deck a.deck = A.deck) (hB : M.deck b.deck = B.deck)
    (ha : Short M a.axis) (hb : Short M b.axis) (hd : IsLocalHomeomorph M.develop)
    (hp : (range a.axis ∩ range b.axis).Nonempty) :
    (range A.axis ∩ range B.axis).Nonempty ∧
      (range A.axis = range B.axis → range a.axis = range b.axis) := by
  by_cases he : range a.axis = range b.axis
  · have ht : range A.axis = range B.axis := by
      rcases primitivePSLAxis_deck_eq_or_inv_of_range_eq a b he with h|h
      · exact pslAxis_range_eq_of_deck_eq A B (by rw [← hA,← hB,h])
      let C := signedTranslatedPSLAxis A 1 true
      have hC : C.deck = A.deck⁻¹ := by
        change 1 * A.deck⁻¹ * 1⁻¹ = _
        group
      have hr : range C.axis = range A.axis := by
        unfold C
        rw [signedTranslatedPSLAxis_range]
        simp
      rw [← hr]
      exact pslAxis_range_eq_of_deck_eq C B (by rw [hC,← hA,← hB,h,map_inv])
    rw [ht, inter_self]
    exact ⟨range_nonempty _,fun _ => he⟩
  obtain ⟨p,hp⟩ := hp
  obtain ⟨h,hc⟩ := Short.cross a.isometry b.isometry ha hb hd he p hp
  rw [← pathLine_range,← pathLine_range] at h hc
  exact ⟨cross_forces_meeting M a b A B hA hB ha hb _ h hc, fun h' =>
    (pathLine_unaligned M a b A B hA hB _ h
      (primitivePSLAxis_deck_eq_or_inv_of_range_eq A B h')).elim⟩

theorem moved_axis (a : PSLAxis Λ) (A : PSLAxis Δ) (d : Deck Λ)
    (hA : M.deck a.deck = A.deck) :
    M.deck (signedTranslatedPSLAxis a d false).deck =
      (signedTranslatedPSLAxis A (M.deck d) false).deck := by
  change M.deck (d * a.deck * d⁻¹) = M.deck d * A.deck * (M.deck d)⁻¹
  rw [map_mul,map_mul,map_inv,hA]

theorem disjoint_of_developed (hd : IsLocalHomeomorph M.develop)
    (a b : PSLAxis Λ) (ha : Short M a.axis) (hb : Short M b.axis)
    (A B : PSLAxis Δ) (hA : M.deck a.deck = A.deck) (hB : M.deck b.deck = B.deck)
    (hdis : Disjoint (pslAxisTrace Δ A) (pslAxisTrace Δ B)) :
    Disjoint (pslAxisTrace Λ a) (pslAxisTrace Λ b) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨x,hx,hxp⟩ ⟨y,hy,hyp⟩
  obtain ⟨d,hdx⟩ := (projection_eq_iff Λ y x).mp (hyp.trans hxp.symm)
  let b' := signedTranslatedPSLAxis b d false
  let B' := signedTranslatedPSLAxis B (M.deck d) false
  have hp : (range a.axis ∩ range b'.axis).Nonempty := by
    refine ⟨x,hx,?_⟩
    unfold b'
    rw [signedTranslatedPSLAxis_range]
    exact ⟨y,hy,hdx⟩
  obtain ⟨z,hz,hz'⟩ := (transfer_meeting M a b' A B' hA (moved_axis M b B d hB)
    ha (hb.move d) hd hp).1
  unfold B' at hz'
  rw [signedTranslatedPSLAxis_range] at hz'
  obtain ⟨w,hw,hwz⟩ := hz'
  exact Set.disjoint_left.mp hdis (show projection Δ z ∈ pslAxisTrace Δ A from ⟨z,hz,rfl⟩)
    ⟨w,hw,(projection_smul Δ (M.deck d) w).symm.trans (congrArg (projection Δ) hwz)⟩

theorem axis_period (a : PSLAxis Λ) (m : ℤ) (t : ℝ) :
    (a.deck ^ m : Deck Λ) • a.axis t = a.axis (t + m * a.period) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, mul_smul, ih]
    change (a.deck : PSL2) • a.axis (t + _ * a.period) = _
    rw [a.translates]
    congr 1
    push_cast
    ring
  | pred m ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, mul_smul, ih]
    apply (isometry_smul ℍ (a.deck : PSL2)).injective
    change (a.deck : PSL2) • ((a.deck : PSL2)⁻¹ • a.axis (t + _ * a.period)) =
      (a.deck : PSL2) • a.axis _
    rw [smul_inv_smul, a.translates]
    congr 1
    push_cast
    ring

theorem same_range_time (a : PSLAxis Λ) (d : Deck Λ)
    (h : range a.axis = (fun x : ℍ => (d : PSL2) • x) '' range a.axis)
    {s t : ℝ} (hs : s ∈ Ico 0 a.period) (ht : t ∈ Ico 0 a.period)
    (he : d • a.axis s = a.axis t) : s = t := by
  let u := fun _ : Fin 1 => a
  have ho : range a.axis = (fun x : ℍ => (1 : PSL2) • x) '' range a.axis := by simp
  let L : LiftedWall Λ u := ⟨range a.axis,0,1,ho⟩
  have hd : d ∈ wallStabilizer Λ u L := h.symm
  rw [wallStabilizer_eq_primitive_zpowers Λ u L 0 1 ho] at hd
  change d ∈ Subgroup.zpowers (1 * a.deck * 1⁻¹) at hd
  rw [one_mul,inv_one,mul_one] at hd
  obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp hd
  rw [axis_period] at he
  have hst := a.isometry.injective he
  rcases lt_trichotomy m 0 with h|h|h
  · have h₁ : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right h₁ a.period_pos.le,hs.2,ht.1]
  · simpa [h] using hst
  have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  linarith [mul_le_mul_of_nonneg_right h₁ a.period_pos.le,hs.1,ht.2]

theorem simple_of_developed (hd : IsLocalHomeomorph M.develop)
    (a : PSLAxis Λ) (ha : Short M a.axis) (A : PSLAxis Δ) (hA : M.deck a.deck = A.deck)
    (hs : InjOn (fun t => projection Δ (A.axis t)) (Ico 0 A.period)) :
    InjOn (fun t => projection Λ (a.axis t)) (Ico 0 a.period) := by
  intro s hs' t ht' hst
  obtain ⟨d,hdx⟩ := (projection_eq_iff Λ _ _).mp hst
  let b := signedTranslatedPSLAxis a d false
  let B := signedTranslatedPSLAxis A (M.deck d) false
  have hp : (range a.axis ∩ range b.axis).Nonempty := by
    refine ⟨a.axis t,mem_range_self _,?_⟩
    unfold b
    rw [signedTranslatedPSLAxis_range]
    exact ⟨_,mem_range_self s,hdx⟩
  obtain ⟨hh,ht⟩ := transfer_meeting M a b A B hA (moved_axis M a A d hA)
    ha (ha.move d) hd hp
  let u := fun _ : Fin 1 => A
  have hcut : IsSimpleCut Δ u :=
    ⟨fun _ => hs, fun i j h => (h (Subsingleton.elim _ _)).elim⟩
  let L : LiftedWall Δ u := ⟨range A.axis,0,1,by simp [u]⟩
  let K : LiftedWall Δ u :=
    ⟨range B.axis,0,M.deck d,signedTranslatedPSLAxis_range A (M.deck d) false⟩
  have he : L = K := by
    by_contra hn
    obtain ⟨p,h₁,h₂⟩ := hh
    exact Set.disjoint_left.mp (native_lifted_walls_disjoint Δ u hcut hn) h₁ h₂
  have hr := ht (congrArg Subtype.val he)
  unfold b at hr
  rw [signedTranslatedPSLAxis_range] at hr
  exact same_range_time a d hr hs' ht' hdx

end WP.V5.GenuineChildCut.TightFill
end
