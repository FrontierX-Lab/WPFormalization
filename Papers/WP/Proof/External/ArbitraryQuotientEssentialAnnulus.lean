import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.PathConnected
import Vendor.PlanarJordan.Schoenflies.JordanClosed
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots
import Papers.WP.Proof.Geometry.ParabolicSelfNormalizer
import Papers.WP.Proof.Topology.Annulus.JordanLoopNormalization
import Papers.WP.Proof.Topology.PlanarNestedAnnulus
import Papers.WP.Proof.Geometry.HyperbolicWholeLoopLift
import Papers.WP.Proof.Geometry.HyperbolicSimplePrimitive
import Papers.WP.Proof.Local.ConformalWitness.AnnulusCandidate.EssentialAnnulus
import Papers.WP.Proof.Local.ConformalWitness.ParabolicLoops.SimplePrimitive
import Papers.WP.Proof.Geometry.HyperbolicLoopStraightening
import Papers.WP.Proof.Critical.ShortConfigurationRecordingLoopHomotopy

/-! The annulus between disjoint freely homotopic essential loops in the
original orbit surface. The original target was approved in
`reviews/arbitrary-quotient-essential-annulus/approval.json`. -/

/-! ## Compact carriers under local homeomorphisms -/

set_option autoImplicit false

open Set Filter Topology

namespace WP.Topology.ActualEssentialAnnulus

variable {X Y : Type*} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T2Space Y] {p : X → Y} {A : Set X}

omit [T2Space X] in
/-- A compact carrier meets any fiber of a local homeomorphism in a finite set. -/
theorem finite_fiber_inter (hp : IsLocalHomeomorph p) (hA : IsCompact A) (y : Y) :
    (A ∩ p ⁻¹' {y}).Finite := by
  have hcompact := hA.inter_right (isClosed_singleton.preimage hp.continuous : IsClosed (p ⁻¹' {y}))
  apply hcompact.finite
  apply (hp.isLocalHomeomorphOn.mono (subset_univ (A ∩ p ⁻¹' {y}))).isDiscrete_of_image
  apply (Set.subsingleton_singleton : ({y} : Set Y).Subsingleton).isDiscrete.mono
  rintro _ ⟨x, hx, rfl⟩
  exact hx.2

omit [T2Space X] in
/-- A real path that meets a compact carrier while avoiding its frontier
has a repeated integer iterate whenever those iterates all project to one point. -/
theorem exists_periodic_collision (hp : IsLocalHomeomorph p) (hA : IsCompact A)
    (F : C(ℝ, X)) (hAvoid : Disjoint (range F) (frontier A))
    (hVisit : ∃ t : ℝ, F t ∈ A) (hPeriod : ∀ n : ℕ, p (F n) = p (F 0)) :
    ∃ m n : ℕ, m < n ∧ F m = F n := by
  have hcover : range F ⊆ interior A ∪ interior Aᶜ := by
    rw [← compl_frontier_eq_union_interior]
    intro z hz hfrontier
    exact Set.disjoint_left.mp hAvoid hz hfrontier
  have hd : Disjoint (interior A) (interior Aᶜ) :=
    (disjoint_compl_right : Disjoint A Aᶜ).mono interior_subset interior_subset
  have hInside : range F ⊆ interior A := by
    apply ((isPreconnected_range F.continuous).subset_or_subset isOpen_interior
      isOpen_interior hd hcover).resolve_right
    intro hOutside
    obtain ⟨t, ht⟩ := hVisit
    have hnot : F t ∈ Aᶜ := interior_subset (hOutside ⟨t, rfl⟩)
    exact hnot ht
  let B := A ∩ p ⁻¹' {p (F 0)}
  let : Finite B := Set.finite_coe_iff.mpr (finite_fiber_inter hp hA (p (F 0)))
  let iterates (n : ℕ) : B :=
    ⟨F n, interior_subset (hInside ⟨n, rfl⟩), hPeriod n⟩
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite iterates
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨m, n, h, congrArg Subtype.val he⟩
  · exact ⟨n, m, h, congrArg Subtype.val he.symm⟩

/-- Compactness and local injectivity make the collision locus closed. If a
collision involves two interior points, openness of the projection makes the
locus open there. A nonempty frontier of uniquely projected points then
excludes collisions in the entire connected carrier. -/
theorem injOn_of_frontier (hp : IsLocalHomeomorph p) (hA : IsCompact A)
    (hconn : IsPreconnected A) (hfrontier : (frontier A).Nonempty)
    (hboundary : InjOn p (frontier A))
    (havoid : Disjoint (p '' interior A) (p '' frontier A)) : InjOn p A := by
  classical
  let pairs : Set (X × X) := {z | p z.1 = p z.2 ∧ z.1 ≠ z.2}
  have hPairs : IsClosed pairs := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change ¬ (p z.1 = p z.2 ∧ z.1 ≠ z.2) at hz
    by_cases he : p z.1 = p z.2
    · have hsame : z.1 = z.2 := by
        by_contra hne
        exact hz ⟨he, hne⟩
      obtain ⟨S, hS, h1, hi⟩ := hp.isLocallyInjective z.1
      have h2 : z.2 ∈ S := hsame ▸ h1
      apply mem_of_superset (prod_mem_nhds (hS.mem_nhds h1) (hS.mem_nhds h2))
      intro w hw hcollision
      exact hcollision.2 (hi hw.1 hw.2 hcollision.1)
    · have hNeOpen : IsOpen {w : X × X | p w.1 ≠ p w.2} :=
        (isClosed_eq (hp.continuous.comp continuous_fst)
          (hp.continuous.comp continuous_snd)).isOpen_compl
      apply mem_of_superset (hNeOpen.mem_nhds he)
      intro w hn hcollision
      exact hn hcollision.1
  let bad : Set X := Prod.fst '' ((A ×ˢ A) ∩ pairs)
  have mem_bad (x : X) : x ∈ bad ↔ x ∈ A ∧ ∃ y ∈ A, p x = p y ∧ x ≠ y := by
    constructor
    · rintro ⟨⟨x', y⟩, ⟨⟨hx, hy⟩, he, hn⟩, rfl⟩
      exact ⟨hx, y, hy, he, hn⟩
    · rintro ⟨hx, y, hy, he, hn⟩
      exact ⟨(x, y), ⟨⟨hx, hy⟩, he, hn⟩, rfl⟩
  have hBadClosed : IsClosed bad :=
    (((hA.prod hA).inter_right hPairs).image continuous_fst).isClosed
  have hGoodFrontier {x : X} (hx : x ∈ frontier A) : x ∉ bad := by
    intro hxb
    obtain ⟨_, y, hy, he, hn⟩ := (mem_bad x).mp hxb
    by_cases hyi : y ∈ interior A
    · exact Set.disjoint_left.mp havoid ⟨y, hyi, rfl⟩ ⟨x, hx, he⟩
    · have hyf : y ∈ frontier A := by
        rw [hA.isClosed.frontier_eq]
        exact ⟨hy, hyi⟩
      exact hn (hboundary hx hyf he)
  have hInt {x : X} (hx : x ∈ A) (hb : x ∈ bad) : x ∈ interior A := by
    by_contra hi
    apply hGoodFrontier _ hb
    rw [hA.isClosed.frontier_eq]
    exact ⟨hx, hi⟩
  have hBadOpen : IsOpen bad := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨hxA, y, hyA, he, hn⟩ := (mem_bad x).mp hx
    have hy : y ∈ bad := (mem_bad y).mpr ⟨hyA, x, hxA, he.symm, hn.symm⟩
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hn
    let N := (U ∩ interior A) ∩ p ⁻¹' (p '' (V ∩ interior A))
    have hN : IsOpen N := (hU.inter isOpen_interior).inter
      ((hp.isOpenMap _ (hV.inter isOpen_interior)).preimage hp.continuous)
    have hxN : x ∈ N := ⟨⟨hxU, hInt hxA hx⟩, y, ⟨hyV, hInt hyA hy⟩, he.symm⟩
    apply mem_of_superset (hN.mem_nhds hxN)
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hz.2
    refine (mem_bad z).mpr ⟨interior_subset hz.1.2, w, interior_subset hw.2, hwz.symm, ?_⟩
    intro heq
    exact Set.disjoint_left.mp hUV hz.1.1 (heq.symm ▸ hw.1)
  have hCover : A ⊆ bad ∪ badᶜ := by simp
  have hAvoid : A ⊆ badᶜ := by
    apply (hconn.subset_or_subset hBadOpen hBadClosed.isOpen_compl disjoint_compl_right hCover).resolve_left
    intro hAll
    obtain ⟨x, hx⟩ := hfrontier
    have hxA : x ∈ A := (hA.isClosed.frontier_eq ▸ hx).1
    exact hGoodFrontier hx (hAll hxA)
  intro x hx y hy he
  by_contra hn
  exact hAvoid hx ((mem_bad x).mpr ⟨hx, y, hy, he, hn⟩)

end WP.Topology.ActualEssentialAnnulus

/-! ## Nested planar Jordan disks -/

set_option autoImplicit false

open Set Schoenflies

namespace WP.Topology.ActualEssentialAnnulus

private theorem on_one_side {C S : Set Plane} (hC : IsSeparating C)
    (hS : IsPreconnected S) (hdis : Disjoint S C) :
    S ⊆ inside C ∨ S ⊆ outside C := by
  apply hS.subset_or_subset hC.isOpen_inside hC.isOpen_outside disjoint_inside_outside
  rw [inside_union_outside]
  intro x hx hc
  exact Set.disjoint_left.mp hdis hx hc

private theorem inside_of_meeting_inside {C S : Set Plane} (hC : IsSeparating C)
    (hS : IsPreconnected S) (hdis : Disjoint S C) {x : Plane}
    (hx : x ∈ S) (hxC : x ∈ inside C) : S ⊆ inside C :=
  (on_one_side hC hS hdis).resolve_right fun hb =>
    Set.disjoint_left.mp disjoint_inside_outside hxC (hb hx)

/-- Disjoint Jordan disks that contain the same point in their interiors
are strictly nested. The sets here use the vendored planar Jordan regions. -/
theorem jordan_disks_nested_of_common_inside {C D : Set Plane} (hC : IsSeparating C)
    (hD : IsSeparating D) (hdis : Disjoint C D) {x : Plane}
    (hxC : x ∈ inside C) (hxD : x ∈ inside D) :
    C ∪ inside C ⊆ inside D ∨ D ∪ inside D ⊆ inside C := by
  have hCconn : IsPreconnected C := by
    obtain ⟨f, hf, rfl⟩ := hC.isJordanCurve
    exact isConnected_I.isPreconnected.image f hf.continuousOn
  rcases on_one_side hD hCconn hdis with hside | hside
  · have hAvoid : Disjoint (outside D) C := by
      apply Set.disjoint_left.mpr
      intro z hz hzC
      exact Set.disjoint_left.mp disjoint_inside_outside (hside hzC) hz
    have hOutside : outside D ⊆ outside C := by
      apply (on_one_side hC hD.isConnected_outside.isPreconnected hAvoid).resolve_left
      intro hFalse
      exact hD.not_isBounded_outside (hC.isBounded_inside.subset hFalse)
    have hAvoidD : Disjoint (inside C) D := by
      rw [← hD.frontier_outside]
      exact (disjoint_inside_outside.mono_right hOutside).frontier_right hC.isOpen_inside
    exact Or.inl (union_subset hside
      (inside_of_meeting_inside hD hC.isConnected_inside.isPreconnected hAvoidD hxC hxD))
  · have hAvoid : Disjoint (inside D) C := by
      apply Set.disjoint_left.mpr
      intro z hz hzC
      exact Set.disjoint_left.mp disjoint_inside_outside hz (hside hzC)
    have hInside : inside D ⊆ inside C :=
      inside_of_meeting_inside hC hD.isConnected_inside.isPreconnected hAvoid hxD hxC
    have hDsub : D ⊆ inside C := by
      intro z hz
      have hzD : z ∈ frontier (inside D) := hD.frontier_inside.symm ▸ hz
      have hzC := closure_mono hInside (frontier_subset_closure hzD)
      rw [closure_eq_self_union_frontier, hC.frontier_inside] at hzC
      exact hzC.resolve_right fun hz' => Set.disjoint_left.mp hdis hz' hz
    exact Or.inr (union_subset hDsub hInside)

end WP.Topology.ActualEssentialAnnulus

/-! ## The primitive cyclic subgroup -/

set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups

namespace WP.Topology.ActualEssentialAnnulus

open WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual deck centralizer of every nonidentity element is cyclic. -/
private theorem exists_cyclic_centralizer (g : Γ) (hg : g ≠ 1) :
    ∃ δ : Γ, ∀ a : Γ, Commute a g ↔ ∃ n : ℤ, a = δ ^ n := by
  rcases lt_or_eq_of_le (abs_trace_ge_two_of_mem Γ g g.property) with h | h
  · obtain ⟨δ, _, _, _, _, _, _, hc⟩ := exists_primitive_root_with_centralizer Γ g h
    exact ⟨δ, hc⟩
  · obtain ⟨δ, _, _, _, _, _, hc⟩ := exists_actual_parabolic_root Γ g hg h.symm
    exact ⟨δ, hc⟩

/-- Two elements of the same nontrivial actual deck centralizer commute. -/
private theorem commute_of_common_centralizer (x y g : Γ) (hg : g ≠ 1)
    (hx : Commute x g) (hy : Commute y g) : Commute x y := by
  obtain ⟨δ, hc⟩ := exists_cyclic_centralizer Γ g hg
  obtain ⟨m, rfl⟩ := (hc x).mp hx
  obtain ⟨n, rfl⟩ := (hc y).mp hy
  exact ((Commute.refl δ).zpow_left m).zpow_right n

/-- A deck element conjugating a nonzero power of a primitive deck element
back into its cyclic group already belongs to that group. -/
theorem primitive_commensurator_mem_zpowers (g a : Γ) (hg : g ≠ 1)
    (hprimitive : ∀ δ : Γ, ∀ k : ℕ, 2 ≤ k → δ ^ k ≠ g)
    (n : ℕ) (hn : 0 < n) (m : ℤ) (hconj : a * g ^ n * a⁻¹ = g ^ m) :
    a ∈ Subgroup.zpowers g := by
  have hgn : g ^ n ≠ 1 := by
    intro he
    apply hprimitive g (n + 1) (by omega)
    rw [pow_succ, he, one_mul]
  have hComm : Commute g (a * g ^ n * a⁻¹) := by
    rw [hconj]
    exact (Commute.refl g).zpow_right m
  have hCancel (x : Γ) : a⁻¹ * (a * x * a⁻¹) * a = x := by group
  have hOther : Commute (a⁻¹ * g * a) (g ^ n) := by
    simpa only [MulAut.conj_apply, hCancel, inv_inv] using
      hComm.map (MulAut.conj a⁻¹)
  have hBoth : Commute (a⁻¹ * g * a) g :=
    commute_of_common_centralizer Γ _ _ _ hgn hOther ((Commute.refl g).pow_right n)
  have hCancel' : a * (a⁻¹ * g * a) * a⁻¹ = g := by group
  have hCommConj : Commute g (a * g * a⁻¹) := by
    simpa only [MulAut.conj_apply, hCancel'] using hBoth.map (MulAut.conj a)
  apply Subgroup.mem_zpowers_iff.mpr
  rcases lt_or_eq_of_le (abs_trace_ge_two_of_mem Γ g g.property) with h | h
  · have ha := commute_of_commute_conjugate_hyperbolic Γ a g h hCommConj
    obtain ⟨k, hk⟩ := (commute_iff_zpow_of_primitive_root Γ g g h hprimitive
      1 (by decide) (by simp) a).mp ha
    exact ⟨k, hk.symm⟩
  · have ha := commute_of_commute_conjugate_parabolic Γ a g hg h.symm hCommConj
    obtain ⟨k, hk⟩ := (primitive_parabolic_centralizer Γ g hg h.symm hprimitive a).mp ha
    exact ⟨k, hk.symm⟩

end WP.Topology.ActualEssentialAnnulus

/-! ## Annuli in the punctured plane -/

set_option autoImplicit false

noncomputable section

open Set Metric Topology
open WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry
open WP.Topology.SimpleLoopPrimitive WP.Topology.PlanarDiskRegion

namespace WP.Topology.ActualEssentialAnnulus

theorem mapLoop_trace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X, Y)) (f : ClosedLoop X) : (mapLoop p f).trace = p '' f.trace := by
  exact Set.range_comp p f.map

theorem mapLoop_circleMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X, Y)) (f : ClosedLoop X) (z : LoopCircle) :
    (mapLoop p f).circleMap z = p (f.circleMap z) := by
  exact Quot.ind (β := fun z => (mapLoop p f).circleMap z = p (f.circleMap z))
    (fun _ => rfl) z

theorem circleMap_range {X : Type*} [TopologicalSpace X] (f : ClosedLoop X) :
    range f.circleMap = f.trace := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact Quot.ind (β := fun z => f.circleMap z ∈ f.trace) (fun t => ⟨t, rfl⟩) z
  · rintro ⟨t, rfl⟩
    exact ⟨Quot.mk loopCircleEndpoint t, rfl⟩

private def planeInclusion : C(PuncturedPlane, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

private lemma jordan_disk_range (E : ℂ ≃ₜ ℂ) :
    range (fun z : ClosedDisk => E z.val) = E '' closedBall 0 1 := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.val, w.property, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩

private def jordanDisk (f : ClosedLoop PuncturedPlane) (E : ℂ ≃ₜ ℂ)
    (hE : ∀ z : UnitSphere, E z.val = planeSphereMap f z) :
    DiskBoundedBy (mapLoop planeInclusion f) where
  map := ⟨fun z => E z.val, E.continuous.comp continuous_subtype_val⟩
  embedding := E.isEmbedding.comp IsEmbedding.subtypeVal
  circle := circleDomain
  boundary z := by
    change E (circleDomain z).val = (mapLoop planeInclusion f).circleMap z
    rw [hE, mapLoop_circleMap]
    change (f.circleMap (circleDomain.symm (circleDomain z))).val = (f.circleMap z).val
    rw [circleDomain.symm_apply_apply]
  inner_open := by
    have he : (fun z : ClosedDisk => E z.val) '' {z : ClosedDisk | dist z.val 0 < 1} =
        E '' ball 0 1 := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.val, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, ball_subset_closedBall hw⟩, hw, rfl⟩
    change IsOpen ((fun z : ClosedDisk => E z.val) '' {z : ClosedDisk | dist z.val 0 < 1})
    rw [he]
    exact E.isOpenMap _ isOpen_ball
  frontier_eq := by
    change frontier (range (fun z : ClosedDisk => E z.val)) = (mapLoop planeInclusion f).trace
    rw [jordan_disk_range, ← E.image_frontier, frontier_closedBall _ one_ne_zero,
      ← circleMap_range]
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      let z : UnitSphere := ⟨w, hw⟩
      refine ⟨circleDomain.symm z, ?_⟩
      exact (hE z).symm
    · rintro ⟨z, rfl⟩
      refine ⟨(circleDomain z).val, (circleDomain z).property, ?_⟩
      rw [hE, mapLoop_circleMap]
      change (f.circleMap (circleDomain.symm (circleDomain z))).val = (f.circleMap z).val
      rw [circleDomain.symm_apply_apply]

private theorem jordan_disk_interior (f : ClosedLoop PuncturedPlane) (E : ℂ ≃ₜ ℂ)
    (hE : ∀ z : UnitSphere, E z.val = planeSphereMap f z) :
    interior (range (jordanDisk f E hE).map) = E '' ball 0 1 := by
  change interior (range (fun z : ClosedDisk => E z.val)) = _
  rw [jordan_disk_range, ← E.image_interior, interior_closedBall _ one_ne_zero]

private theorem jordan_disk_regular (f : ClosedLoop PuncturedPlane) (E : ℂ ≃ₜ ℂ)
    (hE : ∀ z : UnitSphere, E z.val = planeSphereMap f z) :
    closure (interior (range (jordanDisk f E hE).map)) = range (jordanDisk f E hE).map := by
  rw [jordan_disk_interior, ← E.image_closure, closure_ball _ one_ne_zero]
  exact (jordan_disk_range E).symm

private theorem puncture_in_jordan_disk (f : ClosedLoop PuncturedPlane) (E : ℂ ≃ₜ ℂ)
    (hE : ∀ z : UnitSphere, E z.val = planeSphereMap f z) (hf : basedClass f ≠ 1) :
    0 ∈ interior (range (jordanDisk f E hE).map) := by
  rw [jordan_disk_interior]
  exact ⟨E.symm 0, mem_ball_zero_iff.mpr (puncture_inside_of_essential f E hE hf),
    E.apply_symm_apply 0⟩

/-- The actual projected punctured curve bounds a Jordan disk containing
its puncture. Its compact disk is the closure of its interior. -/
theorem essential_punctured_loop_has_jordan_disk (f : ClosedLoop PuncturedPlane)
    (hf : f.Simple) (hEssential : basedClass f ≠ 1) :
    ∃ D : DiskBoundedBy (mapLoop planeInclusion f), 0 ∈ interior (range D.map) ∧
      closure (interior (range D.map)) = range D.map := by
  obtain ⟨E, hE⟩ := exists_jordan_extension f hf
  exact ⟨jordanDisk f E hE, puncture_in_jordan_disk f E hE hEssential, jordan_disk_regular f E hE⟩

private theorem nested_shell_frontier {D E : Set ℂ}
    (hD : IsClosed D) (hE : IsClosed E) (hreg : closure (interior D) = D)
    (hnest : D ⊆ interior E) :
    frontier (E \ interior D) = frontier D ∪ frontier E := by
  have hclosed : IsClosed (E \ interior D) := hE.sdiff isOpen_interior
  have hi : interior (E \ interior D) = interior E \ D := by
    rw [sdiff_eq, interior_inter, interior_compl, hreg, sdiff_eq]
  rw [hclosed.frontier_eq, hi, hD.frontier_eq, hE.frontier_eq]
  ext z
  simp only [Set.mem_sdiff, mem_union]
  constructor
  · rintro ⟨⟨hzE, hziD⟩, hz⟩
    by_cases hzD : z ∈ D
    · exact Or.inl ⟨hzD, hziD⟩
    · exact Or.inr ⟨hzE, fun hziE => hz ⟨hziE, hzD⟩⟩
  · rintro (⟨hzD, hziD⟩ | ⟨hzE, hziE⟩)
    · exact ⟨⟨interior_subset (hnest hzD), hziD⟩, fun hz => hz.2 hzD⟩
    · exact ⟨⟨hzE, fun hz => hziE (hnest (interior_subset hz))⟩, fun hz => hziE hz.1⟩

private theorem closed_disk_range {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    IsClosed (range D.map) := by
  let : CompactSpace ClosedDisk :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  exact (isCompact_range D.map.continuous).isClosed

/-- The actual nested punctured annulus retains its exact realized compact shell. -/
theorem annulus_in_puncture_of_nested_jordan_disks {f g : ClosedLoop PuncturedPlane}
    (D : DiskBoundedBy (mapLoop planeInclusion f)) (E : DiskBoundedBy (mapLoop planeInclusion g))
    (hreg : closure (interior (range D.map)) = range D.map)
    (hzero : 0 ∈ interior (range D.map))
    (hnest : range D.map ⊆ interior (range E.map)) :
    ∃ A : AnnulusBetween f g,
      range A.map = (Subtype.val : PuncturedPlane → ℂ) ⁻¹' (range E.map \ interior (range D.map)) ∧
      frontier (range A.map) = f.trace ∪ g.trace := by
  obtain ⟨A, hA⟩ := WP.Topology.PlanarNestedAnnulus.nested_annulus D E hnest
  have hzeroA : (0 : ℂ) ∉ range A.map := by
    rw [hA]
    exact fun hz => hz.2 hzero
  have hAvoidZero (z : LoopCircle × unitInterval) : A.map z ≠ 0 := fun hz => hzeroA ⟨z, hz⟩
  let m : C(LoopCircle × unitInterval, PuncturedPlane) :=
    ⟨fun z => ⟨A.map z, hAvoidZero z⟩, Continuous.subtype_mk A.map.continuous hAvoidZero⟩
  let B : AnnulusBetween f g := {
    map := m
    injective := fun _ _ he => A.injective (congrArg Subtype.val he)
    endReparam := A.endReparam
    boundary_zero := by
      intro z
      apply Subtype.ext
      exact (A.boundary_zero z).trans (mapLoop_circleMap planeInclusion f z)
    boundary_one := by
      intro z
      apply Subtype.ext
      exact (A.boundary_one z).trans (mapLoop_circleMap planeInclusion g (A.endReparam z))
  }
  have hrange : range B.map = (Subtype.val : PuncturedPlane → ℂ) ⁻¹' range A.map := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, Subtype.ext hp⟩
  refine ⟨B,hrange.trans (congrArg (Set.preimage Subtype.val) hA),?_⟩
  have hOpen : IsOpenMap (Subtype.val : PuncturedPlane → ℂ) :=
    ((isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl).isOpenMap_subtype_val
  rw [hrange, ← hOpen.preimage_frontier_eq_frontier_preimage continuous_subtype_val, hA,
    nested_shell_frontier (closed_disk_range D) (closed_disk_range E) hreg hnest,
    D.frontier_eq, E.frontier_eq, mapLoop_trace, mapLoop_trace, preimage_union]
  exact congrArg₂ (· ∪ ·) (preimage_image_eq _ Subtype.val_injective)
    (preimage_image_eq _ Subtype.val_injective)

private theorem annulus_in_puncture_of_nest {f g : ClosedLoop PuncturedPlane}
    (D : DiskBoundedBy (mapLoop planeInclusion f)) (E : DiskBoundedBy (mapLoop planeInclusion g))
    (hreg : closure (interior (range D.map)) = range D.map)
    (hzero : 0 ∈ interior (range D.map))
    (hnest : range D.map ⊆ interior (range E.map)) :
    ∃ A : AnnulusBetween f g, frontier (range A.map) = f.trace ∪ g.trace := by
  obtain ⟨A, _, hFront⟩ := annulus_in_puncture_of_nested_jordan_disks D E hreg hzero hnest
  exact ⟨A,hFront⟩

/-- Interchange the boundary order of an annulus while keeping the new first
boundary's original circle parametrization. -/
def swapAnnulus {X : Type*} [TopologicalSpace X] {f g : ClosedLoop X}
    (A : AnnulusBetween f g) : AnnulusBetween g f where
  map := A.map.comp ⟨A.endReparam.symm.prodCongr unitInterval.symmHomeomorph,
    (A.endReparam.symm.prodCongr unitInterval.symmHomeomorph).continuous⟩
  injective := A.injective.comp (A.endReparam.symm.prodCongr unitInterval.symmHomeomorph).injective
  endReparam := A.endReparam.symm
  boundary_zero z := by
    change A.map (A.endReparam.symm z, unitInterval.symm 0) = g.circleMap z
    rw [unitInterval.symm_zero, A.boundary_one, A.endReparam.apply_symm_apply]
  boundary_one z := by
    change A.map (A.endReparam.symm z, unitInterval.symm 1) =
      f.circleMap (A.endReparam.symm z)
    rw [unitInterval.symm_one, A.boundary_zero]

theorem swapAnnulus_range {X : Type*} [TopologicalSpace X] {f g : ClosedLoop X}
    (A : AnnulusBetween f g) : range (swapAnnulus A).map = range A.map := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(A.endReparam.symm.prodCongr unitInterval.symmHomeomorph) z, rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := (A.endReparam.symm.prodCongr unitInterval.symmHomeomorph).surjective z
    exact ⟨w, congrArg A.map hw⟩

/-- Two essential disjoint simple circles in the actual punctured plane
bound a compact annulus with its complete frontier recorded. -/
theorem exists_annulus_in_punctured_plane (f g : ClosedLoop PuncturedPlane)
    (hf : f.Simple) (hg : g.Simple) (he : basedClass f ≠ 1) (he' : basedClass g ≠ 1)
    (hdis : Disjoint f.trace g.trace) :
    ∃ A : AnnulusBetween f g, frontier (range A.map) = f.trace ∪ g.trace := by
  obtain ⟨F, hF⟩ := exists_jordan_extension f hf
  obtain ⟨G, hG⟩ := exists_jordan_extension g hg
  let D := jordanDisk f F hF
  let E := jordanDisk g G hG
  have hzeroD : (0 : ℂ) ∈ interior (range D.map) := puncture_in_jordan_disk f F hF he
  have hzeroE : (0 : ℂ) ∈ interior (range E.map) := puncture_in_jordan_disk g G hG he'
  let e := WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph
  have hzeroD' : e 0 ∈ Schoenflies.inside (boundary D) := by
    rw [← diskInterior_eq_inside, diskInterior, diskImage, ← e.image_interior]
    exact ⟨0, hzeroD, rfl⟩
  have hzeroE' : e 0 ∈ Schoenflies.inside (boundary E) := by
    rw [← diskInterior_eq_inside, diskInterior, diskImage, ← e.image_interior]
    exact ⟨0, hzeroE, rfl⟩
  have hdis' : Disjoint (boundary D) (boundary E) := by
    rw [boundary_eq_image_trace, boundary_eq_image_trace, mapLoop_trace, mapLoop_trace]
    exact disjoint_image_of_injective e.injective
      (disjoint_image_of_injective Subtype.val_injective hdis)
  have hn := jordan_disks_nested_of_common_inside
    (Schoenflies.jordan_curve_theorem (isJordanCurve_boundary D))
    (Schoenflies.jordan_curve_theorem (isJordanCurve_boundary E)) hdis' hzeroD' hzeroE'
  rw [← diskImage_eq_boundary_union_inside, ← diskImage_eq_boundary_union_inside,
    ← diskInterior_eq_inside, ← diskInterior_eq_inside] at hn
  have hn' {u v : ClosedLoop ℂ} (D' : DiskBoundedBy u) (E' : DiskBoundedBy v)
      (h : diskImage D' ⊆ diskInterior E') : range D'.map ⊆ interior (range E'.map) := by
    intro x hx
    have he' := h (show e x ∈ diskImage D' from ⟨x, hx, rfl⟩)
    rw [diskInterior, diskImage, ← e.image_interior] at he'
    obtain ⟨y, hy, eq⟩ := he'
    exact e.injective eq ▸ hy
  rcases hn with hn | hn
  · exact annulus_in_puncture_of_nest D E (jordan_disk_regular f F hF) hzeroD (hn' D E hn)
  · obtain ⟨A, hA⟩ := annulus_in_puncture_of_nest E D
      (jordan_disk_regular g G hG) hzeroE (hn' E D hn)
    exact ⟨swapAnnulus A, by rw [swapAnnulus_range, hA, union_comm]⟩

end WP.Topology.ActualEssentialAnnulus

/-! ## Injective descent from the cyclic cover -/

set_option autoImplicit false

noncomputable section

open Set Topology
open scoped UpperHalfPlane MatrixGroups
open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive WP.Topology.PeriodicPathLift
open WP.Geometry.HyperbolicModel

namespace WP.Topology.ActualEssentialAnnulus

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)

local notation "K" => Subgroup.zpowers (γ : SL(2, ℝ))
local notation "hK" => Subgroup.zpowers_le.mpr γ.property
local notation "π" => OrbitSurface.projection Γ
local notation "πK" => OrbitSurface.projection K
local notation "p" => SubgroupLoops.inclusion K Γ hK

local instance cyclicDiscrete : DiscreteTopology K := SubgroupLoops.discrete_of_le K Γ hK
local instance cyclicFree : IsCancelSMul K ℍ := SubgroupLoops.free_of_le K Γ hK

set_option backward.isDefEq.respectTransparency false in
/-- The subgroup quotient is locally a homeomorphism by the two existing
covering projections. This argument also appears in the cyclic face geometry. -/
private theorem cyclic_projection_isLocalHomeomorph : IsLocalHomeomorph p := by
  have hcomp : IsLocalHomeomorphOn (p ∘ πK) univ :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.isLocalHomeomorphOn
  have h := IsLocalHomeomorphOn.of_comp_right hcomp
    (OrbitSurface.projection_isCoveringMap K).isLocalHomeomorph.isLocalHomeomorphOn
  rw [image_univ, (OrbitSurface.projection_surjective K).range_eq] at h
  exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr h

/-- The inclusion of the actual cyclic quotient into the original
orbit surface is locally a homeomorphism. -/
theorem cyclic_projection_local_homeomorph : IsLocalHomeomorph p :=
  cyclic_projection_isLocalHomeomorph Γ γ

/-- The actual cyclic cover is open in its original orbit topology. -/
theorem cyclic_projection_isOpenMap : IsOpenMap p :=
  (cyclic_projection_isLocalHomeomorph Γ γ).isOpenMap

def cyclicGenerator : K := ⟨γ, Subgroup.mem_zpowers _⟩

def cyclicLoop (F : C(unitInterval, ℍ)) (hend : F 1 = (γ : SL(2, ℝ)) • F 0) :
    ClosedLoop (OrbitSurface K) :=
  SubgroupLoops.projectedLoop K F (cyclicGenerator Γ γ) hend

theorem cyclicLoop_basedClass_ne_one (hγ : γ ≠ 1) (F : C(unitInterval, ℍ))
    (hend : F 1 = (γ : SL(2, ℝ)) • F 0) :
    basedClass (cyclicLoop Γ γ F hend) ≠ 1 := by
  intro he
  have hm := FreeLoops.basedClass_projectedLoop K F (cyclicGenerator Γ γ) hend
  change Loops.fundamentalGroupEquiv K (F 0)
    (basedClass (cyclicLoop Γ γ F hend)) = MulOpposite.op (cyclicGenerator Γ γ) at hm
  rw [he] at hm
  have hOne := map_one (Loops.fundamentalGroupEquiv K (F 0))
  have hm' : (1 : Kᵐᵒᵖ) = MulOpposite.op (cyclicGenerator Γ γ) := hOne.symm.trans hm
  have hk := MulOpposite.op_injective hm'.symm
  exact hγ (Subtype.ext (congrArg (fun k : K => (k : SL(2, ℝ))) hk))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem cyclicLoop_mapLoop_eq (f : ClosedLoop (OrbitSurface Γ)) (F : C(unitInterval, ℍ))
    (hF : π ∘ F = f.map) (hend : F 1 = (γ : SL(2, ℝ)) • F 0) :
    mapLoop p (cyclicLoop Γ γ F hend) = f := by
  apply mapLoop_eq_of_pointwise
  intro t
  exact congrFun hF t

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem cyclicLoop_trace_project (f : ClosedLoop (OrbitSurface Γ)) (F : C(unitInterval, ℍ))
    (hF : π ∘ F = f.map) (hend : F 1 = (γ : SL(2, ℝ)) • F 0) :
    p '' (cyclicLoop Γ γ F hend).trace = f.trace := by
  rw [← mapLoop_trace, cyclicLoop_mapLoop_eq Γ γ f F hF hend]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem mem_cover_subgroup_iff (a : Γ) :
    (a : SL(2, ℝ)) ∈ K ↔ a ∈ Subgroup.zpowers γ := by
  rw [Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, Subtype.ext (by simpa only [Subgroup.coe_zpow] using hn)⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    simpa only [Subgroup.coe_zpow] using congrArg (fun b : Γ => (b : SL(2, ℝ))) hn

/-- A compact carrier bounded on this side by the cyclic lift of an original
simple loop has no interior lifts of that original loop. The frontier
hypothesis distinguishes the matching boundary from any other components. -/
private theorem interior_avoids_original_trace (hγ : γ ≠ 1)
    (hprimitive : ∀ δ : Γ, ∀ n : ℕ, 2 ≤ n → δ ^ n ≠ γ)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (F : C(unitInterval, ℍ))
    (hF : π ∘ F = f.map) (hend : F 1 = (γ : SL(2, ℝ)) • F 0)
    {A : Set (OrbitSurface K)} (hA : IsCompact A)
    (hBoundary : (cyclicLoop Γ γ F hend).trace ⊆ frontier A)
    (hMatching : ∀ x ∈ frontier A, p x ∈ f.trace → x ∈ (cyclicLoop Γ γ F hend).trace) :
    Disjoint (p '' interior A) f.trace := by
  let fK := cyclicLoop Γ γ F hend
  let W := FreeLoops.wholeLift Γ F γ hend
  have hW (t : ℝ) : W t = (γ ^ Int.floor t : Γ) • F (fractionParameter t) := by
    calc
      W t = (FreeLoops.deckHomeomorph Γ γ ^ Int.floor t) (F (fractionParameter t)) :=
        periodicExtension_formula (FreeLoops.deckHomeomorph Γ γ) F hend t
      _ = _ := by rw [← map_zpow]; rfl
  have hWInt (n : ℤ) : W n = (γ ^ n : Γ) • F 0 := by
    have hw := periodicExtension_add_int (FreeLoops.deckHomeomorph Γ γ) F hend 0 n
    rw [zero_add, ← map_zpow] at hw
    change W n = (γ ^ n : Γ) • W 0 at hw
    have hzero : W 0 = F 0 := FreeLoops.wholeLift_on_unit Γ F γ hend 0
    rw [hw, hzero]
  apply Set.disjoint_left.mpr
  rintro y ⟨x, hx, hxy⟩ ⟨s, hs⟩
  obtain ⟨u, hu⟩ := OrbitSurface.projection_surjective K x
  have heq : π (F s) = π u := by
    calc
      π (F s) = f.map s := congrFun hF s
      _ = y := hs
      _ = p x := hxy.symm
      _ = π u := congrArg p hu.symm
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ (F s) u).mp heq
  let L : C(ℝ, OrbitSurface K) :=
    ⟨fun t => πK (a • W t),
      (OrbitSurface.continuous_projection K).comp (continuous_const.smul W.continuous)⟩
  have hLs : L (s : ℝ) = x := by
    change πK (a • FreeLoops.wholeLift Γ F γ hend (s : ℝ)) = x
    rw [FreeLoops.wholeLift_on_unit Γ F γ hend s, ha, hu]
  have hProj (t : ℝ) : p (L t) = f.map (fractionParameter t) := by
    change π (a • W t) = _
    rw [hW t, OrbitSurface.projection_smul, OrbitSurface.projection_smul]
    exact congrFun hF _
  have hNot : a ∉ Subgroup.zpowers γ := by
    intro haK
    let aK : K := ⟨a, (mem_cover_subgroup_iff Γ γ a).mpr haK⟩
    have hh : x = πK (F s) := by
      calc
        x = L (s : ℝ) := hLs.symm
        _ = πK (aK • F s) := congrArg (fun z : ℍ => πK (aK • z))
          (FreeLoops.wholeLift_on_unit Γ F γ hend s)
        _ = πK (F s) := OrbitSurface.projection_smul K aK (F s)
    have hxF : x ∈ fK.trace := ⟨s, hh.symm⟩
    exact (hBoundary hxF).2 hx
  have hAvoid : Disjoint (range L) (frontier A) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨t, rfl⟩ ht
    have htrace : p (L t) ∈ f.trace := ⟨fractionParameter t, (hProj t).symm⟩
    obtain ⟨r, hr⟩ := hMatching (L t) ht htrace
    let r₀ := normalizeEndpoint r
    have hr' : πK (F r₀) = L t := (map_normalizeEndpoint fK r).trans hr
    have hparam : fractionParameter t = r₀ := by
      apply hf (fractionParameter_mem_Ico t) (normalizeEndpoint_mem r)
      calc
        f.map (fractionParameter t) = p (L t) := (hProj t).symm
        _ = p (πK (F r₀)) := congrArg p hr'.symm
        _ = f.map r₀ := congrFun hF r₀
    obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff K (a • W t) (F r₀)).mp hr'.symm
    let bΓ : Γ := ⟨b, hK b.property⟩
    have hbΓ : bΓ ∈ Subgroup.zpowers γ :=
      (mem_cover_subgroup_iff Γ γ bΓ).mp b.property
    have hb' : bΓ • (a • W t) = F r₀ := hb
    rw [hW t, hparam] at hb'
    have hcancel : bΓ * a * γ ^ Int.floor t = 1 := by
      apply IsCancelSMul.right_cancel _ _ (F r₀)
      simpa only [mul_smul, one_smul] using hb'
    have ha' : a = bΓ⁻¹ * (bΓ * a * γ ^ Int.floor t) * (γ ^ Int.floor t)⁻¹ := by group
    rw [hcancel, mul_one] at ha'
    apply hNot
    rw [ha']
    exact (Subgroup.zpowers γ).mul_mem ((Subgroup.zpowers γ).inv_mem hbΓ)
      ((Subgroup.zpowers γ).inv_mem (Subgroup.zpow_mem_zpowers _ _))
  have hLNat (n : ℕ) : L n = πK (a • (γ ^ n : Γ) • F 0) := by
    change πK (a • W (n : ℝ)) = _
    have hh := congrArg (fun z : ℍ => πK (a • z)) (hWInt (n : ℤ))
    simpa only [Int.cast_natCast, zpow_natCast] using hh
  have hPeriod (n : ℕ) : p (L n) = p (L 0) := by
    have hzero : L 0 = πK (a • (γ ^ (0 : ℕ) : Γ) • F 0) := by
      simpa only [Nat.cast_zero] using hLNat 0
    rw [hLNat n, hzero]
    change π (a • (γ ^ n : Γ) • F 0) = π (a • (γ ^ (0 : ℕ) : Γ) • F 0)
    simp only [OrbitSurface.projection_smul]
  have hp : IsLocalHomeomorph p := cyclic_projection_isLocalHomeomorph Γ γ
  have hVisit : ∃ t : ℝ, L t ∈ A := ⟨s, hLs.symm ▸ interior_subset hx⟩
  obtain ⟨m, n, hmn, hCollision⟩ := exists_periodic_collision hp hA L hAvoid hVisit hPeriod
  rw [hLNat m, hLNat n] at hCollision
  obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff K _ _).mp hCollision
  let bΓ : Γ := ⟨b, hK b.property⟩
  have hbΓ : bΓ ∈ Subgroup.zpowers γ :=
    (mem_cover_subgroup_iff Γ γ bΓ).mp b.property
  have hc : bΓ * a * γ ^ m = a * γ ^ n := by
    apply IsCancelSMul.right_cancel _ _ (F 0)
    simpa only [mul_smul] using
      (show bΓ • (a • (γ ^ m : Γ) • F 0) = a • (γ ^ n : Γ) • F 0 from hb)
  have hn : (n - m) + m = n := Nat.sub_add_cancel hmn.le
  have hmul : (a * γ ^ (n - m)) * γ ^ m = a * γ ^ n := by
    rw [mul_assoc, ← pow_add, hn]
  have hc' : bΓ * a = a * γ ^ (n - m) := mul_right_cancel (hc.trans hmul.symm)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hbΓ
  have hConj : a * γ ^ (n - m) * a⁻¹ = γ ^ k := by
    rw [← hc', mul_assoc, mul_inv_cancel, mul_one, hk]
  exact hNot (primitive_commensurator_mem_zpowers Γ γ a hγ hprimitive
    (n - m) (Nat.sub_pos_of_lt hmn) k hConj)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem injOn_cyclic_trace (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : π ∘ F = f.map)
    (hend : F 1 = (γ : SL(2, ℝ)) • F 0) :
    InjOn p (cyclicLoop Γ γ F hend).trace := by
  let fK := cyclicLoop Γ γ F hend
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ he
  have hst : normalizeEndpoint s = normalizeEndpoint t := by
    apply hf (normalizeEndpoint_mem s) (normalizeEndpoint_mem t)
    rw [map_normalizeEndpoint f s, map_normalizeEndpoint f t, ← congrFun hF s, ← congrFun hF t]
    exact he
  rw [← map_normalizeEndpoint fK s, ← map_normalizeEndpoint fK t, hst]

/-- Descent of the actual cyclic annulus with all four original parametrization
fields. Both families of possible foreign boundary lifts are excluded. -/
theorem cyclic_annulus_projection_injOn (hγ : γ ≠ 1)
    (hprimitive : ∀ δ : Γ, ∀ n : ℕ, 2 ≤ n → δ ^ n ≠ γ)
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (hdis : Disjoint f.trace g.trace)
    (F G : C(unitInterval, ℍ)) (hF : π ∘ F = f.map) (hG : π ∘ G = g.map)
    (hFend : F 1 = (γ : SL(2, ℝ)) • F 0) (hGend : G 1 = (γ : SL(2, ℝ)) • G 0)
    (A : AnnulusBetween (cyclicLoop Γ γ F hFend) (cyclicLoop Γ γ G hGend))
    (hA : frontier (range A.map) =
      (cyclicLoop Γ γ F hFend).trace ∪ (cyclicLoop Γ γ G hGend).trace) :
    InjOn p (range A.map) := by
  let fK := cyclicLoop Γ γ F hFend
  let gK := cyclicLoop Γ γ G hGend
  have hfK : p '' fK.trace = f.trace := cyclicLoop_trace_project Γ γ f F hF hFend
  have hgK : p '' gK.trace = g.trace := cyclicLoop_trace_project Γ γ g G hG hGend
  have hfInj := injOn_cyclic_trace Γ γ f hf F hF hFend
  have hgInj := injOn_cyclic_trace Γ γ g hg G hG hGend
  have hfFront : fK.trace ⊆ frontier (range A.map) := hA.symm ▸ subset_union_left
  have hgFront : gK.trace ⊆ frontier (range A.map) := hA.symm ▸ subset_union_right
  have hMatchF (x) (hx : x ∈ frontier (range A.map)) (hpx : p x ∈ f.trace) : x ∈ fK.trace := by
    rcases (hA ▸ hx) with h | h
    · exact h
    · exact (Set.disjoint_left.mp hdis hpx (hgK ▸ mem_image_of_mem p h)).elim
  have hMatchG (x) (hx : x ∈ frontier (range A.map)) (hpx : p x ∈ g.trace) : x ∈ gK.trace := by
    rcases (hA ▸ hx) with h | h
    · exact (Set.disjoint_left.mp hdis (hfK ▸ mem_image_of_mem p h) hpx).elim
    · exact h
  have hcompact : IsCompact (range A.map) := isCompact_range A.map.continuous
  have hAvoidF := interior_avoids_original_trace Γ γ hγ hprimitive f hf F hF hFend
    hcompact hfFront hMatchF
  have hAvoidG := interior_avoids_original_trace Γ γ hγ hprimitive g hg G hG hGend
    hcompact hgFront hMatchG
  have hAvoid : Disjoint (p '' interior (range A.map)) (p '' frontier (range A.map)) := by
    rw [hA, image_union, hfK, hgK]
    exact disjoint_union_right.mpr ⟨hAvoidF, hAvoidG⟩
  have hBoundary : InjOn p (frontier (range A.map)) := by
    intro x hx y hy he
    rcases (hA ▸ hx) with hx' | hx' <;> rcases (hA ▸ hy) with hy' | hy'
    · exact hfInj hx' hy' he
    · exact (Set.disjoint_left.mp hdis (hfK ▸ mem_image_of_mem p hx')
        (he.symm ▸ (hgK ▸ mem_image_of_mem p hy'))).elim
    · exact (Set.disjoint_left.mp hdis (hfK ▸ mem_image_of_mem p hy')
        (he ▸ (hgK ▸ mem_image_of_mem p hx'))).elim
    · exact hgInj hx' hy' he
  have hNonempty : (frontier (range A.map)).Nonempty :=
    ⟨fK.map 0, hfFront ⟨0, rfl⟩⟩
  have hp : IsLocalHomeomorph p := cyclic_projection_isLocalHomeomorph Γ γ
  let circle := WP.Critical.ShortConfiguration.loopCircleHomeomorphAddCircle.symm
  let : PreconnectedSpace LoopCircle := circle.surjective.denseRange.preconnectedSpace
    circle.continuous
  exact injOn_of_frontier hp hcompact (isPreconnected_range A.map.continuous)
    hNonempty hBoundary hAvoid

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem descend_projecting_cyclic_annulus
    (f g : ClosedLoop (OrbitSurface Γ))
    (F G : C(unitInterval, ℍ)) (hF : π ∘ F = f.map) (hG : π ∘ G = g.map)
    (hFend : F 1 = (γ : SL(2, ℝ)) • F 0) (hGend : G 1 = (γ : SL(2, ℝ)) • G 0)
    (A : AnnulusBetween (cyclicLoop Γ γ F hFend) (cyclicLoop Γ γ G hGend))
    (hInj : InjOn p (range A.map)) : Nonempty (AnnulusBetween f g) := by
  let fK := cyclicLoop Γ γ F hFend
  let gK := cyclicLoop Γ γ G hGend
  have hfe (z : LoopCircle) : p (fK.circleMap z) = f.circleMap z :=
    (mapLoop_circleMap p fK z).symm.trans
      (congrArg (fun u : ClosedLoop (OrbitSurface Γ) => u.circleMap z)
        (cyclicLoop_mapLoop_eq Γ γ f F hF hFend))
  have hge (z : LoopCircle) : p (gK.circleMap z) = g.circleMap z :=
    (mapLoop_circleMap p gK z).symm.trans
      (congrArg (fun u : ClosedLoop (OrbitSurface Γ) => u.circleMap z)
        (cyclicLoop_mapLoop_eq Γ γ g G hG hGend))
  refine ⟨⟨ContinuousMap.comp (p) A.map, ?_, A.endReparam, ?_, ?_⟩⟩
  · intro x y he
    exact A.injective (hInj ⟨x, rfl⟩ ⟨y, rfl⟩ he)
  · intro z
    exact (congrArg p (A.boundary_zero z)).trans (hfe z)
  · intro z
    exact (congrArg p (A.boundary_one z)).trans (hge (A.endReparam z))

/-- An injectively projecting cyclic annulus keeps the original boundaries. -/
theorem descend_cyclic_annulus (hγ : γ ≠ 1)
    (hprimitive : ∀ δ : Γ, ∀ n : ℕ, 2 ≤ n → δ ^ n ≠ γ)
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (hdis : Disjoint f.trace g.trace)
    (F G : C(unitInterval, ℍ)) (hF : π ∘ F = f.map) (hG : π ∘ G = g.map)
    (hFend : F 1 = (γ : SL(2, ℝ)) • F 0) (hGend : G 1 = (γ : SL(2, ℝ)) • G 0)
    (A : AnnulusBetween (cyclicLoop Γ γ F hFend) (cyclicLoop Γ γ G hGend))
    (hA : frontier (range A.map) =
      (cyclicLoop Γ γ F hFend).trace ∪ (cyclicLoop Γ γ G hGend).trace) :
    Nonempty (AnnulusBetween f g) := by
  exact descend_projecting_cyclic_annulus Γ γ f g F G hF hG hFend hGend A
    (cyclic_annulus_projection_injOn Γ γ hγ hprimitive f g hf hg hdis
      F G hF hG hFend hGend A hA)

end WP.Topology.ActualEssentialAnnulus

/-! ## The original free homotopy and its boundary parameters -/

set_option autoImplicit false

noncomputable section

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups
open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.ParabolicLoops

namespace WP.Topology.ActualEssentialAnnulus

private theorem reverseCircle_respects (s t : unitInterval) (h : loopCircleEndpoint s t) :
    (Quot.mk loopCircleEndpoint (unitInterval.symm s) : LoopCircle) =
      Quot.mk loopCircleEndpoint (unitInterval.symm t) := by
  rcases h with ⟨rfl, rfl⟩
  rw [unitInterval.symm_zero, unitInterval.symm_one]
  exact (Quot.sound (show loopCircleEndpoint 0 1 from ⟨rfl, rfl⟩)).symm

private def reverseCircleContinuous : C(LoopCircle, LoopCircle) where
  toFun := Quot.lift (fun t => Quot.mk loopCircleEndpoint (unitInterval.symm t))
    reverseCircle_respects
  continuous_toFun :=
    continuous_quot_lift _ (continuous_quot_mk.comp unitInterval.continuous_symm)

private theorem reverseCircle_involutive : Function.Involutive reverseCircleContinuous := by
  intro z
  refine Quot.ind (β := fun z => reverseCircleContinuous (reverseCircleContinuous z) = z)
    (fun t => ?_) z
  change Quot.mk loopCircleEndpoint (unitInterval.symm (unitInterval.symm t)) =
    Quot.mk loopCircleEndpoint t
  rw [unitInterval.symm_symm]

private def reverseCircle : LoopCircle ≃ₜ LoopCircle where
  toFun := reverseCircleContinuous
  invFun := reverseCircleContinuous
  left_inv := reverseCircle_involutive
  right_inv := reverseCircle_involutive
  continuous_toFun := reverseCircleContinuous.continuous
  continuous_invFun := reverseCircleContinuous.continuous

private theorem reverse_circleMap {X : Type*} [TopologicalSpace X] (g : ClosedLoop X)
    (z : LoopCircle) : g.reverse.circleMap z = g.circleMap (reverseCircle z) :=
  Quot.ind (β := fun z => g.reverse.circleMap z = g.circleMap (reverseCircle z)) (fun _ => rfl) z

private theorem simple_of_circleMap_injective {X : Type*} [TopologicalSpace X]
    (f : ClosedLoop X) (hf : Function.Injective f.circleMap) : f.Simple := by
  intro s hs t ht he
  exact WP.Critical.ShortConfiguration.loopCircle_mk_injOn hs ht (hf he)

private theorem reverse_simple {X : Type*} [TopologicalSpace X] (g : ClosedLoop X)
    (hg : g.Simple) : g.reverse.Simple := by
  apply simple_of_circleMap_injective
  intro z w he
  apply reverseCircle.injective
  apply circleMap_injective_of_simple g hg
  simpa only [reverse_circleMap] using he

private theorem reverse_trace {X : Type*} [TopologicalSpace X] (g : ClosedLoop X) :
    g.reverse.trace = g.trace := by
  ext x
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨unitInterval.symm t, ht⟩
  · rintro ⟨t, ht⟩
    refine ⟨unitInterval.symm t, ?_⟩
    change g.map (unitInterval.symm (unitInterval.symm t)) = x
    rw [unitInterval.symm_symm, ht]

private def original_annulus_of_punctured_rendering {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ PuncturedPlane) (f g : ClosedLoop X)
    (A : AnnulusBetween (mapLoop (homeomorphMap e) f) (mapLoop (homeomorphMap e) g)) :
    AnnulusBetween f g :=
  {
    map := (homeomorphMap e.symm).comp A.map
    injective := e.symm.injective.comp A.injective
    endReparam := A.endReparam
    boundary_zero := by
      intro z
      change e.symm (A.map (z, 0)) = f.circleMap z
      rw [A.boundary_zero]
      change e.symm ((mapLoop (homeomorphMap e) f).circleMap z) = f.circleMap z
      rw [mapLoop_circleMap]
      exact e.symm_apply_apply _
    boundary_one := by
      intro z
      change e.symm (A.map (z, 1)) = g.circleMap (A.endReparam z)
      rw [A.boundary_one]
      change e.symm ((mapLoop (homeomorphMap e) g).circleMap (A.endReparam z)) = _
      rw [mapLoop_circleMap]
      exact e.symm_apply_apply _
  }

private theorem original_annulus_of_punctured_rendering_range {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ PuncturedPlane) (f g : ClosedLoop X)
    (A : AnnulusBetween (mapLoop (homeomorphMap e) f) (mapLoop (homeomorphMap e) g)) :
    range (original_annulus_of_punctured_rendering e f g A).map = e.symm '' range A.map :=
  Set.range_comp e.symm A.map

private theorem original_annulus_of_punctured_rendering_frontier {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ PuncturedPlane) (f g : ClosedLoop X)
    (A : AnnulusBetween (mapLoop (homeomorphMap e) f) (mapLoop (homeomorphMap e) g))
    (hA : frontier (range A.map) = (mapLoop (homeomorphMap e) f).trace ∪ (mapLoop (homeomorphMap e) g).trace) :
    frontier (range (original_annulus_of_punctured_rendering e f g A).map) = f.trace ∪ g.trace := by
  have himage (S : Set X) : e.symm '' e '' S = S := by
    rw [image_image]
    simp
  rw [original_annulus_of_punctured_rendering_range, ← e.symm.image_frontier, hA, image_union]
  change e.symm '' (mapLoop (homeomorphMap e) f).trace ∪
    e.symm '' (mapLoop (homeomorphMap e) g).trace = _
  rw [mapLoop_trace, mapLoop_trace]
  exact congrArg₂ (· ∪ ·) (himage f.trace) (himage g.trace)

/-- Transport an actual nested annulus through its original punctured
rendering and retain the full rendered compact shell. -/
theorem exists_original_annulus_with_exact_punctured_shell {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ PuncturedPlane) (f g : ClosedLoop X)
    (D : DiskBoundedBy (mapLoop planeInclusion (mapLoop (homeomorphMap e) f)))
    (E : DiskBoundedBy (mapLoop planeInclusion (mapLoop (homeomorphMap e) g)))
    (hreg : closure (interior (range D.map)) = range D.map)
    (hzero : 0 ∈ interior (range D.map))
    (hNest : range D.map ⊆ interior (range E.map)) :
    ∃ A : AnnulusBetween f g,
      range A.map = (fun x => (e x).val) ⁻¹' (range E.map \ interior (range D.map)) ∧
      frontier (range A.map) = f.trace ∪ g.trace := by
  obtain ⟨A, hRange, hFront⟩ := annulus_in_puncture_of_nested_jordan_disks D E hreg hzero hNest
  refine ⟨original_annulus_of_punctured_rendering e f g A,?_,original_annulus_of_punctured_rendering_frontier e f g A hFront⟩
  rw [original_annulus_of_punctured_rendering_range, hRange, e.image_symm]
  rfl

private theorem exists_annulus_via_punctured_plane {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ PuncturedPlane) (f g : ClosedLoop X) (hf : f.Simple) (hg : g.Simple)
    (he : basedClass f ≠ 1) (he' : basedClass g ≠ 1) (hdis : Disjoint f.trace g.trace) :
    ∃ A : AnnulusBetween f g, frontier (range A.map) = f.trace ∪ g.trace := by
  let fC := mapLoop (homeomorphMap e) f
  let gC := mapLoop (homeomorphMap e) g
  have hd : Disjoint fC.trace gC.trace := by
    change Disjoint (mapLoop (homeomorphMap e) f).trace (mapLoop (homeomorphMap e) g).trace
    rw [mapLoop_trace, mapLoop_trace]
    exact disjoint_image_of_injective e.injective hdis
  obtain ⟨A, hA⟩ := exists_annulus_in_punctured_plane fC gC
    (mapLoop_homeomorph_simple e f hf) (mapLoop_homeomorph_simple e g hg)
    (mapLoop_homeomorph_essential e f he) (mapLoop_homeomorph_essential e g he') hd
  exact ⟨original_annulus_of_punctured_rendering e f g A,
    original_annulus_of_punctured_rendering_frontier e f g A hA⟩

private theorem essential_endpoint_ne_one
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : basedClass f ≠ 1)
    (F : C(unitInterval, ℍ)) (hF : OrbitSurface.projection Γ ∘ F = f.map)
    (γ : Γ) (hend : F 1 = (γ : SL(2, ℝ)) • F 0) : γ ≠ 1 := by
  intro hγ
  have he : SubgroupLoops.projectedLoop Γ F γ hend = f := by
    apply WP.Critical.ShortConfiguration.ClosedLoop.ext_map
    ext t
    exact congrFun hF t
  apply hf
  rw [← he]
  apply (Loops.fundamentalGroupEquiv Γ (F 0)).injective
  rw [FreeLoops.basedClass_projectedLoop]
  calc
    MulOpposite.op γ = MulOpposite.op (1 : Γ) := congrArg MulOpposite.op hγ
    _ = _ := (map_one (Loops.fundamentalGroupEquiv Γ (F 0))).symm

/-- Read the compact embedded carrier on the actual primitive cyclic
quotient from already aligned literal lifts of both boundaries. -/
theorem exists_cyclic_annulus_carrier_of_aligned_lifts
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (F G : C(unitInterval, ℍ)) (γ : Γ) (hγ : γ ≠ 1)
    (hF : OrbitSurface.projection Γ ∘ F = f.map)
    (hG : OrbitSurface.projection Γ ∘ G = g.map)
    (hendF : F 1 = (γ : SL(2, ℝ)) • F 0) (hendG : G 1 = (γ : SL(2, ℝ)) • G 0)
    (hdis : Disjoint f.trace g.trace) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    ∃ A : AnnulusBetween (cyclicLoop Γ γ F hendF) (cyclicLoop Γ γ G hendG),
      frontier (range A.map) = (cyclicLoop Γ γ F hendF).trace ∪ (cyclicLoop Γ γ G hendG).trace ∧
      InjOn p (range A.map) := by
  let K : Subgroup SL(2, ℝ) := Subgroup.zpowers (γ : SL(2, ℝ))
  have hK : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let p := SubgroupLoops.inclusion K Γ hK
  have hData : (∀ δ : Γ, ∀ n : ℕ, 2 ≤ n → δ ^ n ≠ γ) ∧
      Nonempty (OrbitSurface K ≃ₜ PuncturedPlane) := by
    rcases lt_or_eq_of_le (abs_trace_ge_two_of_mem Γ γ γ.property) with hh | hp
    · exact ⟨FreeLoops.primitive_of_simple_hyperbolic_lift Γ f hf F
        (congrFun hF) γ hendF hh, ⟨quotientPuncture γ hh⟩⟩
    · have hpar := hp.symm
      have hprim := primitive_of_simple_parabolic_lift Γ f hf F (congrFun hF) γ hendF hγ hpar
      obtain ⟨P, δ, q, n, hq, hn, hframe, _, _, _, hroot, _⟩ :=
        exists_actual_parabolic_cusp_frame Γ γ hγ hpar
      have hOne : n = 1 := by
        by_contra hne
        exact hprim δ n (by omega) hroot.symm
      have heq : δ = γ := by simpa only [hOne, pow_one] using hroot.symm
      subst δ
      exact ⟨hprim, ⟨parabolicQuotientPuncture P γ q hframe hq⟩⟩
  obtain ⟨hprimitive, ⟨e⟩⟩ := hData
  let fK := cyclicLoop Γ γ F hendF
  let gK := cyclicLoop Γ γ G hendG
  have hfK : fK.Simple := SubgroupLoops.projectedLoop_simple K Γ hK f hf F
    (congrFun hF) (cyclicGenerator Γ γ) hendF
  have hgK : gK.Simple := SubgroupLoops.projectedLoop_simple K Γ hK g hg G
    (congrFun hG) (cyclicGenerator Γ γ) hendG
  have hdisK : Disjoint fK.trace gK.trace := by
    apply Set.disjoint_left.mpr
    intro x hxf hxg
    exact Set.disjoint_left.mp hdis
      (cyclicLoop_trace_project Γ γ f F hF hendF ▸ mem_image_of_mem p hxf)
      (cyclicLoop_trace_project Γ γ g G hG hendG ▸ mem_image_of_mem p hxg)
  obtain ⟨A, hA⟩ := exists_annulus_via_punctured_plane e fK gK hfK hgK
    (cyclicLoop_basedClass_ne_one Γ γ hγ F hendF)
    (cyclicLoop_basedClass_ne_one Γ γ hγ G hendG) hdisK
  exact ⟨A, hA, cyclic_annulus_projection_injOn Γ γ hγ hprimitive f g hf hg hdis
    F G hF hG hendF hendG A hA⟩

private theorem ordinary_annulus_of_freelyHomotopic
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (he : basedClass f ≠ 1) (hhom : f.FreelyHomotopic g) (hdis : Disjoint f.trace g.trace) :
    Nonempty (AnnulusBetween f g) := by
  obtain ⟨F, γ, hF, hendF⟩ := FreeLoops.exists_deck_lift Γ f
  obtain ⟨G, hG, hendG⟩ := FreeLoops.exists_lift_of_freelyHomotopic Γ f g hhom F hF γ hendF
  have hγ : γ ≠ 1 := essential_endpoint_ne_one Γ f he F hF γ hendF
  obtain ⟨A, _, hInj⟩ := exists_cyclic_annulus_carrier_of_aligned_lifts Γ f g hf hg F G γ hγ
    hF hG hendF hendG hdis
  exact descend_projecting_cyclic_annulus Γ γ f g F G hF hG hendF hendG A hInj

/-- The original ordinary target. In the reversed free-homotopy case the
circle involution is composed into the second boundary reparametrization. -/
theorem essential_annulus_proved :
    WP.V5.Local.ConformalWitness.AnnulusCandidate.EssentialAnnulusTarget := by
  unfold WP.V5.Local.ConformalWitness.AnnulusCandidate.EssentialAnnulusTarget
  intro Γ hDiscrete hFree f g hf hg he hhom hdis
  rcases hhom with h | h
  · exact ordinary_annulus_of_freelyHomotopic Γ f g hf hg he h hdis
  · have hdis' : Disjoint f.trace g.reverse.trace := by
      rw [reverse_trace]
      exact hdis
    obtain ⟨A⟩ := ordinary_annulus_of_freelyHomotopic Γ f g.reverse hf
      (reverse_simple g hg) he h hdis'
    refine ⟨⟨A.map, A.injective, A.endReparam.trans reverseCircle, A.boundary_zero, ?_⟩⟩
    intro z
    exact (A.boundary_one z).trans (reverse_circleMap g (A.endReparam z))

end WP.Topology.ActualEssentialAnnulus

namespace WP.V5.Local.ConformalWitness.OrdinaryEssentialAnnulus

/-- The exact ordinary annulus target with its original boundary parameters. -/
theorem essential_annulus :
    WP.V5.Local.ConformalWitness.AnnulusCandidate.EssentialAnnulusTarget :=
  WP.Topology.ActualEssentialAnnulus.essential_annulus_proved

end WP.V5.Local.ConformalWitness.OrdinaryEssentialAnnulus
