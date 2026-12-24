import Papers.WP.Proof.Topology.CanonicalOrientableIntegralBoundary

/-! Prescribe degrees on any two free sides of the actual canonical polygon. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.Topology WP.Topology.CanonicalOrientableBoundary
open LeanEval.Topology.ClassificationOfSurfaces

open WP.Topology.StandardPolygonDisk WP.Topology.PartialMatchingClassification

private def matchingToPairedDisk {n : ℕ} (M : FiniteSideMatching n) :
    Quot M.relation ≃ₜ PairedDisk n (Finset.univ.filter (fun i => M.mate i ≠ i)) M.mate :=
  Homeomorph.Quot.congrRight fun x y => by
    constructor
    · rintro ⟨i,hi,t,hx,hy⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,t,
        (standardDiskArc_eq_matchingArc M i t).symm ▸ hx,
        (standardDiskArc_eq_matchingArc M (M.mate i) (unitInterval.symm t)).symm ▸ hy⟩
    · rintro ⟨i,hi,t,hx,hy⟩
      exact ⟨i,(Finset.mem_filter.mp hi).2,t,
        (standardDiskArc_eq_matchingArc M i t) ▸ hx,
        (standardDiskArc_eq_matchingArc M (M.mate i) (unitInterval.symm t)) ▸ hy⟩

private theorem orientable_exists_degree_map (p b : ℕ) (c : Corner p b → ℤ)
    (hSum : ∑ i, c i = 0)
    (hPair : ∀ i, (matching p b).mate i ≠ i → c ((matching p b).mate i) = -c i) :
    ∃ F : C(Quot (OrientableRel p b), Circle), ∀ i t,
      F (Quot.mk (OrientableRel p b) ((matching p b).arc i t)) =
        Hatcher.Circle.expMap ((c i : ℝ) * t.val) := by
  let M := matching p b
  let S := Finset.univ.filter (fun i => M.mate i ≠ i)
  obtain ⟨F,hF⟩ := pairedDisk_exists_prescribed_side_circle_map _ S M.mate c hSum
    (fun i hi => hPair i (Finset.mem_filter.mp hi).2)
  let e := (matchingBenchmarkHomeomorph p b).symm.trans (matchingToPairedDisk M)
  let h := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  refine ⟨⟨h ∘ F ∘ e,h.continuous.comp (F.continuous.comp e.continuous)⟩,?_⟩
  intro i t
  change h (F (e (Quot.mk (OrientableRel p b) (M.arc i t)))) = _
  have hz : e (Quot.mk (OrientableRel p b) (M.arc i t)) =
      Quot.mk (pairedDiskRelation _ S M.mate) (M.arc i t) := by
    change matchingToPairedDisk M ((matchingBenchmarkHomeomorph p b).symm
      (Quot.mk (OrientableRel p b) (M.arc i t))) = _
    rw [←matchingBenchmarkHomeomorph_mk,Homeomorph.symm_apply_apply]
    rfl
  rw [hz,←standardDiskArc_eq_matchingArc M,hF]
  change AddCircle.homeomorphCircle one_ne_zero
    (((c i : ℝ) * t.val : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,div_one,
    Hatcher.Circle.expMap_apply]


theorem polygon_degree_pair (p b : ℕ) (t i : Fin b) :
    ∃ F : C(Quot (OrientableRel p b), Circle), ∀ (j : Fin b) (s : unitInterval),
      F (freeArc p b j s) =
        Hatcher.Circle.expMap (((if t = j then 1 else 0) - (if i = j then 1 else 0)) * s.val) := by
  let c (k : Corner p b) : ℤ :=
    (if B p b t 1 = k then 1 else 0) - (if B p b i 1 = k then 1 else 0)
  have hs : ∑ k, c k = 0 := by simp [c,Finset.sum_sub_distrib]
  have hm (j : Fin b) : (matching p b).mate (B p b j 1) = B p b j 1 :=
    mate_B p b j 1
  have hp (k : Corner p b) (hk : (matching p b).mate k ≠ k) :
      c ((matching p b).mate k) = -c k := by
    have h₁ (j : Fin b) : B p b j 1 ≠ k := fun h => hk (h ▸ hm j)
    have h₂ (j : Fin b) : B p b j 1 ≠ (matching p b).mate k := fun h =>
      h₁ j ((matching p b).mate.injective ((hm j).trans h))
    simp [c,h₁,h₂]
  obtain ⟨F,hF⟩ := orientable_exists_degree_map p b c hs hp
  refine ⟨F,fun j s => ?_⟩
  have he (a : Fin b) : B p b a 1 = B p b j 1 ↔ a = j := by
    constructor
    · intro h
      simpa [label_B] using congrArg (label p b) h
    exact fun h => h ▸ rfl
  rw [freeArc, hF]
  simp [c, he]

theorem routed_degree_pair (g b : ℕ) (t i base : Fin b) (hv : 1 ≤ g ∨ 1 ≤ b)
    (p : ∀ j, Path (freeArc g b base 0) (freeArc g b j 0)) :
    ∃ χ : FundamentalGroup (Quot (OrientableRel g b)) (freeArc g b base 0) → ℝ,
      (∀ a c, χ (a * c) = χ a + χ c) ∧ ∀ j,
        χ (routedLoopClass (p j) (canonicalBoundaryLoop g b hv j)) =
          (if t = j then 1 else 0) - (if i = j then 1 else 0) := by
  obtain ⟨F,hF⟩ := polygon_degree_pair g b t i
  have h₀ (j : Fin b) : F (freeArc g b j 0) = 1 := by rw [hF]; simp
  let f := windingCharacter F (h₀ base)
  refine ⟨fun a => ((f a).toAdd : ℝ), ?_, ?_⟩
  · intro a c
    simp only [map_mul, toAdd_mul, Int.cast_add]
  intro j
  let d : ℤ := (if t = j then 1 else 0) - (if i = j then 1 else 0)
  have he : f (routedLoopClass (p j) (canonicalBoundaryLoop g b hv j)) =
      Multiplicative.ofAdd d := by
    apply windingCharacter_routed_loop F (h₀ base) (h₀ j) (p j) (canonicalBoundaryLoop g b hv j)
    intro s
    simpa [d, canonicalBoundaryLoop] using hF j s
  simp [he,d]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
