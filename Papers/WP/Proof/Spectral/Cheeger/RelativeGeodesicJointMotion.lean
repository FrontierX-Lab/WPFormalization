import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalPlacement

/-! Finite gluing of supported motions on the original cut and their genuine covering lifts. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FreeLoops
open WP.External.ShortLoopStraighteningGeometry
open scoped ContDiff MatrixGroups Manifold UpperHalfPlane

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- The stationary ambient isotopy on the original cut. -/
def CompactCutIsotopy.identity : CompactCutIsotopy Γ C where
  map _ := Homeomorph.refl _
  start := rfl
  smooth := contMDiff_snd
  smooth_inverse _ := contMDiff_id
  supported := ⟨∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩

private theorem motion_mem_region (A : CompactCutIsotopy Γ C) {U : Set (OrbitSurface Γ)}
    (hFix : ∀ t x, x ∉ U → A.map t x = x) {x : OrbitSurface Γ} (hx : x ∈ U) (t : ℝ) :
    A.map t x ∈ U := by
  by_contra hn
  have he : A.map t x = x := (A.map t).injective (hFix t (A.map t x) hn)
  exact hn (he.symm ▸ hx)

/-- On each of finitely many disjoint regions, a single compactly supported
motion reproduces the chosen local motion at every time. -/
theorem exists_joint_cut_isotopy {ι : Type*} (I : Finset ι)
    (U : ι → Set (OrbitSurface Γ)) (A : ι → CompactCutIsotopy Γ C)
    (hDisj : (↑I : Set ι).PairwiseDisjoint U)
    (hFix : ∀ i ∈ I, ∀ t x, x ∉ U i → (A i).map t x = x) :
    ∃ B : CompactCutIsotopy Γ C,
      (∀ i ∈ I, ∀ t x, x ∈ U i → B.map t x = (A i).map t x) ∧
      ∀ t x, (∀ i ∈ I, x ∉ U i) → B.map t x = x := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨CompactCutIsotopy.identity, by simp, fun _ _ _ => rfl⟩
  | @insert i I hi ih =>
    have hOld : (↑I : Set ι).PairwiseDisjoint U :=
      hDisj.subset fun _ hj => Finset.mem_insert_of_mem hj
    obtain ⟨B, hB, hBfix⟩ := ih hOld
      (fun j hj => hFix j (Finset.mem_insert_of_mem hj))
    have hAB (j : ι) (hj : j ∈ I) : Disjoint (U i) (U j) :=
      hDisj (Finset.mem_insert_self i I) (Finset.mem_insert_of_mem hj)
        (fun e => hi (e ▸ hj))
    refine ⟨B.followedBy (A i), ?_, ?_⟩
    · intro j hj t x hx
      change (A i).map t (B.map t x) = (A j).map t x
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hBfix t x (fun k hk hkx => Set.disjoint_left.mp (hAB k hk) hx hkx)]
      · rw [hB j hj t x hx]
        have hy := motion_mem_region (A j) (hFix j (Finset.mem_insert_of_mem hj)) hx t
        exact hFix i (Finset.mem_insert_self i I) t _
          (fun h => Set.disjoint_left.mp (hAB j hj) h hy)
    · intro t x hx
      change (A i).map t (B.map t x) = x
      rw [hBfix t x (fun j hj => hx j (Finset.mem_insert_of_mem hj))]
      exact hFix i (Finset.mem_insert_self i I) t x (hx i (Finset.mem_insert_self i I))

/-- Agreements through the time path lift literally with the same initial point. -/
theorem CompactCutIsotopy.coverLift_eq_of_motion_eq
    (A B : CompactCutIsotopy Γ C) (z : ℍ)
    (h : ∀ t : unitInterval, A.map t.val (OrbitSurface.projection Γ z) =
      B.map t.val (OrbitSurface.projection Γ z)) :
    ∀ t : unitInterval, A.coverLift (t, z) = B.coverLift (t, z) := by
  let f := fun t : unitInterval => A.coverLift (t, z)
  let g := fun t : unitInterval => B.coverLift (t, z)
  have hProj : OrbitSurface.projection Γ ∘ f = OrbitSurface.projection Γ ∘ g := by
    funext t
    exact (A.coverLift_projected t z).trans ((h t).trans (B.coverLift_projected t z).symm)
  have hEq : f = g := (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
      (A.coverLift.continuous.comp (continuous_id.prodMk continuous_const))
      (B.coverLift.continuous.comp (continuous_id.prodMk continuous_const)) hProj 0
      (by dsimp [f, g]; simp)
  exact congrFun hEq

/-- Joint compression preserves the same actual covering lift on each region,
so the corresponding coordinate terminal curves and deck seams can be reused. -/
theorem exists_joint_cut_isotopy_with_lifts {ι : Type*} (I : Finset ι)
    (U : ι → Set (OrbitSurface Γ)) (A : ι → CompactCutIsotopy Γ C)
    (hDisj : (↑I : Set ι).PairwiseDisjoint U)
    (hFix : ∀ i ∈ I, ∀ t x, x ∉ U i → (A i).map t x = x) :
    ∃ B : CompactCutIsotopy Γ C,
      (∀ i ∈ I, ∀ (p : ℍ), OrbitSurface.projection Γ p ∈ U i →
        ∀ t : unitInterval, B.coverLift (t, p) = (A i).coverLift (t, p)) ∧
      ∀ t x, (∀ i ∈ I, x.val ∉ U i) → B.restrict t x = x := by
  obtain ⟨B, hB, hOutside⟩ := exists_joint_cut_isotopy I U A hDisj hFix
  refine ⟨B, ?_, ?_⟩
  · intro i hi p hp
    exact B.coverLift_eq_of_motion_eq (A i) p (fun t => hB i hi t.val _ hp)
  · intro t x hx
    exact Subtype.ext (hOutside t x.val hx)

/-- A motion fixing a projected point throughout its time path fixes the
actual lift of that point throughout the same path. -/
theorem CompactCutIsotopy.coverLift_eq_self_of_projected_fixed
    (A : CompactCutIsotopy Γ C) (z : ℍ)
    (hFixed : ∀ t : unitInterval, A.map t.val (OrbitSurface.projection Γ z) =
      OrbitSurface.projection Γ z) (t : unitInterval) : A.coverLift (t, z) = z := by
  have hEq := A.coverLift_eq_of_motion_eq CompactCutIsotopy.identity z hFixed t
  let I : CompactCutIsotopy Γ C := CompactCutIsotopy.identity
  have hPaths : (fun s : unitInterval => I.coverLift (s, z)) = (fun _ => z) := by
    apply (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
      (I.coverLift.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    · funext s
      exact I.coverLift_projected s z
    · exact I.coverLift_zero z
  exact hEq.trans (congrFun hPaths t)

/-- Compose successive single-curve placements. A step may act on an
unplaced curve and its whole neighborhood, provided it fixes the preceding
terminal curves throughout its time path. -/
theorem exists_initial_cut_placement_of_successive_motions {n : ℕ}
    (step : ℕ → CompactCutIsotopy Γ C)
    (initial terminal : Fin n → unitInterval → ℍ)
    (hPlace : ∀ i (s : unitInterval),
      (step i.val).coverLift
        (1, (CompactCutIsotopy.identity.iterate step i.val).coverLift (1, initial i s)) = terminal i s)
    (hFixed : ∀ i k, i.val < k → k < n → ∀ (s t : unitInterval),
      (step k).map t.val (OrbitSurface.projection Γ (terminal i s)) =
        OrbitSurface.projection Γ (terminal i s)) :
    ∃ A : CompactCutIsotopy Γ C, ∀ i (s : unitInterval),
      A.coverLift (1, initial i s) = terminal i s := by
  refine ⟨CompactCutIsotopy.identity.iterate step n, ?_⟩
  intro i s
  have hAt : ∀ k, i.val + 1 ≤ k → k ≤ n →
      (CompactCutIsotopy.identity.iterate step k).coverLift (1, initial i s) = terminal i s := by
    intro k hik
    induction k, hik using Nat.le_induction with
    | base =>
      intro _
      rw [CompactCutIsotopy.iterate, CompactCutIsotopy.coverLift_followedBy]
      exact hPlace i s
    | succ k hik ih =>
      intro hk
      rw [CompactCutIsotopy.iterate, CompactCutIsotopy.coverLift_followedBy,
        ih ((Nat.le_succ k).trans hk)]
      exact (step k).coverLift_eq_self_of_projected_fixed (terminal i s)
        (hFixed i k hik (Nat.lt_of_succ_le hk) s) 1
  exact hAt n i.isLt le_rfl

/-- Assemble finite separated compressions on the original cut. Each local
motion transports its assigned lifted curve exactly. The finite union of
the closed supports controls the stabilized colors and limits to the actual
walls and ignored remnants. -/
def CutTerminalPlacement.of_componentwise_compression
    {n : ℕ} {ι : Type*} [Fintype ι]
    (D : Set (Space Γ C)) (f : Fin n → ClosedLoop (Space Γ C))
    (walls ignored : Set (Space Γ C))
    (hOldFrontier : frontier D = ⋃ i, (f i).trace)
    (A : CompactCutIsotopy Γ C) (localMotion : ℕ → ι → CompactCutIsotopy Γ C)
    (region : ι → ℕ → Set (OrbitSurface Γ)) (component : Fin n → ι)
    (hClosed : ∀ j k, IsClosed (region j k)) (hAnti : ∀ j, Antitone (region j))
    (hDisj : ∀ k, (univ : Set ι).PairwiseDisjoint (fun j => region j k))
    (hFixed : ∀ k j t x, x ∉ region j k → (localMotion k j).map t x = x)
    (hLimit : (⋃ j, ⋂ k, Subtype.val ⁻¹' region j k : Set (Space Γ C)) = walls ∪ ignored)
    (hWallNull : ∀ j, canonicalArea Γ C (⋂ k, Subtype.val ⁻¹' region j k) = 0)
    (hIgnoredClosed : IsClosed ignored) (hIgnoredDenseCompl : Dense ignoredᶜ)
    (hConn : ∀ x ∉ walls, ∃ V : Set (Space Γ C), IsOpen V ∧ x ∈ V ∧
      Disjoint V walls ∧ IsPreconnected (V \ ignored))
    (trace : Fin n → StraighteningTrace) (frame : Fin n → SL(2, ℝ)) (deck : Fin n → Γ)
    (hDeck : ∀ i r s,
      (deck i : SL(2, ℝ)) • (frame i • (trace i).coordinatePoint r s) =
        frame i • (trace i).coordinatePoint r (s + (trace i).initialCurve.displacement))
    (hInitial : ∀ (i : Fin n) (t : unitInterval),
      OrbitSurface.projection Γ (frame i • (trace i).initialPoint t.val) = ((f i).map t).val)
    (terminal : ℕ → Fin n → LiftedCurve)
    (hModel : ∀ k i, (trace i).IsTerminalCurve k (terminal k i))
    (hInitialMotion : ∀ i (t : unitInterval),
      A.coverLift (1, frame i • (trace i).initialPoint t.val) =
        frame i • (trace i).curvePoint (terminal 0 i) t.val)
    (hLocal : ∀ k i (t : unitInterval),
      (localMotion k (component i)).coverLift
          (1, frame i • (trace i).curvePoint (terminal k i) t.val) =
        frame i • (trace i).curvePoint (terminal (k + 1) i) t.val)
    (hIn : ∀ k i (t : unitInterval),
      OrbitSurface.projection Γ (frame i • (trace i).curvePoint (terminal k i) t.val) ∈
        region (component i) k) :
    CutTerminalPlacement D f walls := by
  classical
  have hJoint (k : ℕ) : ∃ B : CompactCutIsotopy Γ C,
      (∀ j (p : ℍ), OrbitSurface.projection Γ p ∈ region j k →
        ∀ t : unitInterval, B.coverLift (t, p) = (localMotion k j).coverLift (t, p)) ∧
      ∀ t x, (∀ j, x.val ∉ region j k) → B.restrict t x = x := by
    simpa using exists_joint_cut_isotopy_with_lifts Finset.univ
      (fun j => region j k) (localMotion k) (by simpa using hDisj k) (fun j _ => hFixed k j)
  choose step hStepLift hStepFixed using hJoint
  have hLiftEnd (k : ℕ) (i : Fin n) (t : unitInterval) :
      (A.iterate step k).coverLift (1, frame i • (trace i).initialPoint t.val) =
        frame i • (trace i).curvePoint (terminal k i) t.val := by
    apply A.iterated_lift_endpoint step _ (fun k => frame i • (trace i).curvePoint (terminal k i) t.val)
      (hInitialMotion i t)
    intro k
    rw [hStepLift k (component i) _ (hIn k i t) 1, hLocal k i t]
  let V (k : ℕ) (j : ι) : Set (Space Γ C) := Subtype.val ⁻¹' region j k
  let U (k : ℕ) := ⋃ j, V k j
  have hUanti : Antitone U := fun a b hab =>
    iUnion_mono fun j => preimage_mono (hAnti j hab)
  have hUclosed (k : ℕ) : IsClosed (U k) :=
    isClosed_iUnion_of_finite fun j => (hClosed j k).preimage continuous_subtype_val
  have hUlimit : (⋂ k, U k) = walls ∪ ignored := by
    calc
      (⋂ k, U k) = ⋃ j, ⋂ k, V k j :=
        Set.iInter_iUnion_of_antitone (fun j a b hab => preimage_mono (hAnti j hab))
      _ = walls ∪ ignored := hLimit
  have hNull : canonicalArea Γ C (walls ∪ ignored) = 0 := by
    rw [← hLimit]
    exact measure_iUnion_null hWallNull
  have hUfixed (k : ℕ) (x : Space Γ C) (hx : x ∉ U k) : (step k).restrict 1 x = x :=
    hStepFixed k 1 x fun j hj => hx (mem_iUnion.mpr ⟨j, hj⟩)
  have hEnds (k : ℕ) (i : Fin n) : (A.iterate step k).restrict 1 '' (f i).trace ⊆ U k := by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    apply mem_iUnion.mpr
    refine ⟨component i, ?_⟩
    change (A.iterate step k).map 1 ((f i).map t).val ∈ region (component i) k
    rw [← hInitial i t]
    have hProjected := (A.iterate step k).coverLift_projected 1 (frame i • (trace i).initialPoint t.val)
    change _ = (A.iterate step k).map 1 (OrbitSurface.projection Γ
      (frame i • (trace i).initialPoint t.val)) at hProjected
    rw [hLiftEnd] at hProjected
    rw [← hProjected]
    exact hIn k i t
  exact CutTerminalPlacement.of_shrinking_motion D f walls ignored hOldFrontier A step
    (StraighteningAnnulus.of_actual_endpoints f (A.iterate step) trace frame deck hDeck
      hInitial terminal hModel hLiftEnd)
    U hUanti hUclosed hUlimit hNull hIgnoredClosed hIgnoredDenseCompl hConn hUfixed hEnds

end WP.Spectral.RelativeGeodesic
