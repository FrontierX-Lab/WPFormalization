import Papers.WP.Proof.Tight.JointTightKTree
import Papers.WP.Proof.Tight.JointCuspHits
import Papers.WP.Proof.Tight.JointCuspRun
import Papers.WP.Proof.Geometry.ConvexGeodesicBoundaryCrossing
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes

/-! An axis elliptic after filling must backtrack at two consecutive hits
of one cut, related by a filling kernel element stabilizing the chamber. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightTurn
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open WP.Geometry.HyperbolicModel.ConvexDomain

open CuspRun
variable {Γ : SurfaceGroup} {m : ℕ} (A : Fin m → PSLAxis Γ)
    (ha : IsSimpleCut Γ A) (a : PSLAxis Γ)
    (hn : ∀ i, ¬ pslConjugateOrInverse (A i).deck a.deck)
local notation "B" => a.axis
local notation "p" => a.period
local notation "C" => componentRegion Γ A

def hits : Set ℝ := {s | (B) s ∉ CutTree.cutOpen Γ A}

include hn in
theorem wall (L : LiftedWall Γ A) : Set.Subsingleton {t : ℝ | (B) t ∈ L.val} := by
  intro s hs t ht
  by_contra he
  obtain ⟨i, d, hd⟩ := L.property
  let c := signedTranslatedPSLAxis (A i) d false
  have h : L.val = range c.axis :=
    hd.trans (signedTranslatedPSLAxis_range (A i) d false).symm
  have hl := line_range_eq_of_two_points c.axis (B) c.isometry a.isometry
    (a.isometry.injective.ne he) (h.subset hs) (h.subset ht)
    (mem_range_self s) (mem_range_self t)
  apply hn i
  refine ⟨d, ?_⟩
  rcases primitivePSLAxis_deck_eq_or_inv_of_range_eq c a hl with e | e
  · exact Or.inl e
  right
  change a.deck = (d * (A i).deck * d⁻¹)⁻¹ at e
  rw [e]
  group

lemma some_wall {s : ℝ} (h : s ∈ hits A a) : ∃ L : LiftedWall Γ A, (B) s ∈ L.val := by
  have he : (B) s ∈ projection Γ ⁻¹' downstairsCut Γ A := not_not.mp h
  rwa [preimage_downstairsCut_eq_liftedWalls, mem_iUnion] at he

include hn in
theorem finite (s t : ℝ) : (hits A a ∩ Icc s t).Finite := by
  let K := (B) '' Icc s t
  have hK : IsCompact K := isCompact_Icc.image a.isometry.continuous
  have hf := native_lifted_walls_finite_meeting_compact Γ A K hK
  apply (hf.biUnion (fun L _ => (wall A a hn L).finite)).subset
  rintro r ⟨hr, hr'⟩
  obtain ⟨L, hL⟩ := some_wall A a hr
  exact mem_iUnion₂.mpr ⟨L, ⟨_, hL, mem_image_of_mem _ hr'⟩, hL⟩

lemma periodic : Periodic (fun s => s ∈ hits A a) (p) := by
  intro s
  change ((B) (s + (p)) ∉ CutTree.cutOpen Γ A) = _
  rw [← a.translates, cutOpen_deck Γ A a.deck]
  rfl

lemma region {s t : ℝ} (hs : s ∈ hits A a) (ht : t ∈ hits A a)
    (hst : s < t) (h : ∀ r ∈ Ioo s t, r ∉ hits A a) :
    ∃ v : Vertex Γ A, Through v (B) s t := by
  have hOpen : (B) '' Ioo s t ⊆ CutTree.cutOpen Γ A := by
    rintro _ ⟨r, hr, rfl⟩
    exact not_not.mp (h r hr)
  obtain ⟨x, hx⟩ := exists_between hst
  have hx' : (B) x ∈ (B) '' Ioo s t := mem_image_of_mem _ hx
  let z : CutTree.CutPoint Γ A := ⟨(B) x, hOpen hx'⟩
  let v := ConnectedComponents.mk z
  have hSub : (B) '' Ioo s t ⊆ (C) v := by
    rw [componentRegion_eq_componentIn Γ A v z rfl]
    exact (isPreconnected_Ioo.image (B) a.isometry.continuous.continuousOn
      ).subset_connectedComponentIn hx' hOpen
  exact ⟨v, hst, fun hx => hs hx.1, fun hx => ht hx.1,
    fun u h' => hSub (mem_image_of_mem _ h')⟩

include hn in
theorem next_hit (s : ℝ) (hs : s ∈ hits A a) :
    ∃ v : Vertex Γ A, ∃ t ∈ hits A a, Through v (B) s t ∧ t ≤ s + (p) := by
  let F := hits A a ∩ Ioc s (s + (p))
  have hf : F.Finite := (finite A a hn s (s + (p))).subset
    (fun _ hu => ⟨hu.1, hu.2.1.le, hu.2.2⟩)
  have hm : s + (p) ∈ hits A a := (periodic A a s).mpr hs
  obtain ⟨t, ⟨ht, hl, hr⟩, he⟩ := Set.exists_min_image F id hf
    ⟨_, hm, lt_add_of_pos_right _ a.period_pos, le_rfl⟩
  obtain ⟨v, hv⟩ := region A a hs ht hl (fun u hu hu' =>
    (not_le.mpr hu.2) (he u ⟨hu', hu.1, hu.2.le.trans hr⟩))
  exact ⟨v, t, ht, hv, hr⟩

include hn in
theorem prev_hit (s : ℝ) (hs : s ∈ hits A a) :
    ∃ v : Vertex Γ A, ∃ t ∈ hits A a, Through v (B) t s := by
  let F := hits A a ∩ Ico (s - (p)) s
  have hf : F.Finite := (finite A a hn (s - (p)) s).subset
    (fun _ hu => ⟨hu.1, hu.2.1, hu.2.2.le⟩)
  have hm : s - (p) ∈ hits A a := ((periodic A a).sub_eq s).mpr hs
  obtain ⟨t, ⟨ht, hl, hr⟩, he⟩ := Set.exists_max_image F id hf
    ⟨_, hm, le_rfl, sub_lt_self _ a.period_pos⟩
  obtain ⟨v, hv⟩ := region A a ht hs hr (fun u hu hu' =>
    (not_le.mpr hu.1) (he u ⟨hu', hl.trans hu.1.le, hu.2⟩))
  exact ⟨v, t, ht, hv⟩

lemma shift {v : Vertex Γ A} {s t : ℝ} (h : Through v (B) s t) :
    Through (a.deck • v) (B) (s + (p)) (t + (p)) := by
  have he (x : ℝ) : (B) (x + (p)) ∈ (C) (a.deck • v) ↔ (B) x ∈ (C) v := by
    change _ ∈ (C) (componentAction Γ A a.deck v) ↔ _
    rw [← a.translates, componentRegion_move]
    exact (isometry_smul ℍ (a.deck : PSL2)).injective.mem_set_image
  refine ⟨add_lt_add_left h.1 _, mt (he _).mp h.2.1, mt (he _).mp h.2.2.1, ?_⟩
  intro x hx
  rw [← sub_add_cancel x (p), he]
  exact h.2.2.2 _ ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma unique {x y : Vertex Γ A} {s t u : ℝ}
    (hx : Through x (B) s t) (hy : Through y (B) s u) : x = y := by
  obtain ⟨r, hr, h⟩ := exists_between (lt_min hx.1 hy.1)
  exact (hx.2.2.2 r ⟨hr, h.trans_le (min_le_left _ _)⟩).2.symm.trans
    (hy.2.2.2 r ⟨hr, h.trans_le (min_le_right _ _)⟩).2

include hn in
theorem maximum (h : (hits A a).Nonempty) (f : Vertex Γ A → ℕ)
    (hf : ∀ v, f (a.deck • v) = f v) :
    ∃ y : Vertex Γ A, ∃ s ∈ hits A a, ∃ t ∈ hits A a,
      Through y (B) s t ∧ t ≤ s + (p) ∧
        ∀ x u w, u ∈ hits A a → Through x (B) u w → f x ≤ f y := by
  classical
  let v (s : ℝ) (hs : s ∈ hits A a) := (next_hit A a hn s hs).choose
  have hv (s : ℝ) (hs : s ∈ hits A a) :
      ∃ t ∈ hits A a, Through (v s hs) (B) s t ∧ t ≤ s + (p) :=
    (next_hit A a hn s hs).choose_spec
  let H (s : ℝ) := if hs : s ∈ hits A a then f (v s hs) else 0
  have read {s t : ℝ} {x : Vertex Γ A} (hs : s ∈ hits A a) (hx : Through x (B) s t) :
      H s = f x := by
    obtain ⟨_, _, he, _⟩ := hv s hs
    rw [show H s = f (v s hs) from dite_eq_left hs, unique A a he hx]
  have hH : Periodic H (p) := by
    intro s
    by_cases hs : s ∈ hits A a
    · obtain ⟨_, _, hx, _⟩ := hv s hs
      rw [read ((periodic A a s).mpr hs) (shift A a hx), hf, read hs hx]
    simp only [H, dite_eq_right hs, dite_eq_right (mt (periodic A a s).mp hs)]
  let F := hits A a ∩ Icc 0 (p)
  have reduced (s : ℝ) (hs : s ∈ hits A a) : ∃ t ∈ F, H t = H s := by
    obtain ⟨t, z, ht, rfl⟩ := axis_parameter_period_reduction (p) s a.period_pos
    have h₁ := (periodic A a).zsmul z t
    have h₂ := hH.zsmul z t
    rw [zsmul_eq_mul] at h₁ h₂
    exact ⟨t, ⟨h₁.mp hs, ht.1, ht.2.le⟩, h₂.symm⟩
  obtain ⟨s, hs⟩ := h
  obtain ⟨r, hr, _⟩ := reduced s hs
  obtain ⟨u, hu, he⟩ := Set.exists_max_image F H (finite A a hn _ _) ⟨r, hr⟩
  obtain ⟨t, ht, hv', hle⟩ := hv u hu.1
  refine ⟨_, _, hu.1, _, ht, hv', hle, ?_⟩
  intro x l w hl hx
  obtain ⟨z, hz, hEq⟩ := reduced l hl
  have hb := he z hz
  rwa [hEq, read hl hx, read hu.1 hv'] at hb

include ha in
lemma on_frontier (L : LiftedWall Γ A) {x : ℍ} (hx : x ∈ L.val)
    {v : Vertex Γ A} (hv : x ∈ closure ((C) v)) :
    L.val ⊆ frontier ((C) v) := by
  obtain ⟨c, d, _, _, _, hc, hd, hg⟩ := wall_two_chambers Γ A ha L
  obtain ⟨U, hU, hxU, hS⟩ := hg x hx
  obtain ⟨z, hz, hzv⟩ := mem_closure_iff_nhds.mp hv U (hU.mem_nhds hxU)
  rcases hS hz with (hz' | hz') | hz'
  · have he : z ∈ projection Γ ⁻¹' downstairsCut Γ A := by
      rw [preimage_downstairsCut_eq_liftedWalls]
      exact mem_iUnion.mpr ⟨L, hz'⟩
    exact (hzv.1 he).elim
  · rw [hzv.2.symm.trans hz'.2]; exact hc
  rw [hzv.2.symm.trans hz'.2]; exact hd

lemma ends {x : Vertex Γ A} {s t : ℝ} (h : Through x (B) s t) :
    (B) s ∈ closure ((C) x) ∧ (B) t ∈ closure ((C) x) := by
  have h' : (B) '' Icc s t ⊆ closure ((C) x) := by
    rw [← closure_Ioo h.1.ne]
    refine (image_closure_subset_closure_image a.isometry.continuous).trans (closure_mono ?_)
    rintro _ ⟨r, hr, rfl⟩
    exact h.2.2.2 r hr
  exact ⟨h' (mem_image_of_mem _ (left_mem_Icc.mpr h.1.le)),
    h' (mem_image_of_mem _ (right_mem_Icc.mpr h.1.le))⟩

lemma different {x y : Vertex Γ A} {s t u : ℝ}
    (hx : Through x (B) s t) (hy : Through y (B) t u) : x ≠ y := by
  rintro rfl
  obtain ⟨l, hl⟩ := exists_between hx.1
  obtain ⟨r, hr⟩ := exists_between hy.1
  exact hx.2.2.1 (between x _ a.isometry l t r (hx.2.2.2 l hl) (hy.2.2.2 r hr)
    hl.2.le hr.1.le)

def Return (S : Set (Deck Γ)) : Prop :=
  ∃ (c : Vertex Γ A) (L : LiftedWall Γ A) (d : Deck Γ) (s t : ℝ),
    d ∈ Subgroup.normalClosure S ∧ d • c = c ∧ moveWall Γ A d L ≠ L ∧
    L.val ⊆ frontier ((C) c) ∧ (B) s ∈ L.val ∧ (B) t ∈ (moveWall Γ A d L).val ∧
    Through c (B) s t ∧ t ≤ s + (p)

include ha hn in
theorem backtrack (S : Set (Deck Γ))
    (hf : ∀ d ∈ S, ∃ v : Vertex Γ A, d • v = v)
    (h : (hits A a).Nonempty) (v : Vertex Γ A)
    (hv : ∃ d ∈ Subgroup.normalClosure S, d • v = a.deck • v) :
    Return A a S := by
  have ht := native_dualGraph_isTree Γ A ha
  have he (g : Deck Γ) (x y : Vertex Γ A) := (native_dualGraph_adj_equivariant Γ A g x y).mpr
  let f := TightKTree.height ht S v
  obtain ⟨y, s, hs, t, hu, hy, hle, hmax⟩ :=
    maximum A a hn h f (TightKTree.preserves ht he S hf a.deck v hv)
  obtain ⟨x, l, hl, hx⟩ := prev_hit A a hn s hs
  obtain ⟨z, r, _, hz, _⟩ := next_hit A a hn t hu
  obtain ⟨L, hL⟩ := some_wall A a hs
  obtain ⟨M, hM⟩ := some_wall A a hu
  have h₁ := on_frontier A ha L hL (ends A a hx).2
  have h₂ := on_frontier A ha L hL (ends A a hy).1
  have h₃ := on_frontier A ha M hM (ends A a hz).1
  have h₄ := on_frontier A ha M hM (ends A a hy).2
  have b := (different A a hy hz).symm
  have u₁ : (dualGraph Γ A).Adj x y := ⟨different A a hx hy, L, h₁, h₂⟩
  have u₂ : (dualGraph Γ A).Adj z y := ⟨b, M, h₃, h₄⟩
  obtain ⟨d, hd, hx', hy'⟩ := TightKTree.backtrack ht he S hf u₁ u₂ v
    (hmax x l s hl hx) (hmax z t r hu hz)
  change componentAction Γ A d x = z at hx'
  change componentAction Γ A d y = y at hy'
  have hl₁ := moveWall_frontier Γ A d L h₁
  have hl₂ := moveWall_frontier Γ A d L h₂
  rw [hx'] at hl₁
  rw [hy'] at hl₂
  have heq := common_wall_unique Γ A ha b hl₁ hl₂ h₃ h₄
  refine ⟨y, L, d, s, t, hd, hy', ?_, h₂, hL, heq.symm ▸ hM, hy, hle⟩
  intro H
  rw [← heq, H] at hM
  exact hy.1.ne (wall A a hn L hL hM)

end WP.V5.GenuineChildCut.TightTurn
end
