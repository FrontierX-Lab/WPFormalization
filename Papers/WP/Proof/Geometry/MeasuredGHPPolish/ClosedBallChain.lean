import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions
import Papers.WP.Proof.Geometry.MeasuredGHPPolish.IncreasingMeasures
import Mathlib.Topology.MetricSpace.Gluing

/-! Construction of an actual proper pointed measured space from a
chain of compatible compact measured closed balls. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped ENNReal NNReal Topology

namespace WP.V5.MeasuredGeometry.PolishConstruction

/-- If each compact stage is precisely a closed ball of the next one,
its metric inductive limit is proper and the measures glue on its actual balls. -/
theorem exists_proper_of_closedBall_chain
    (Z : ℕ → CompactPointedMeasured) (r : ℕ → ℝ≥0)
    (hR : Monotone r) (hUnbounded : Tendsto (fun n => (r n : ℝ)) atTop atTop)
    (hWithin : ∀ n (x : Z n), dist x (Z n).root ≤ (r n : ℝ))
    (hZ : ∀ n, RootedMeasuredIsometry (Z n).toPointedMeasured
      ((Z (n + 1)).toProper.closedBall (r n)).toPointedMeasured) :
    ∃ P : ProperPointedMeasured,
      ∀ n, RootedMeasuredIsometry (Z n).toPointedMeasured
        (P.closedBall (r n)).toPointedMeasured := by
  choose φ hφroot hφmeasure using hZ
  let f (n : ℕ) (x : Z n) : Z (n + 1) := (φ n x).val
  have hf (n : ℕ) : Isometry (f n) := isometry_subtype_coe.comp (φ n).isometry
  have hfroot (n : ℕ) : f n (Z n).root = (Z (n + 1)).root := congrArg Subtype.val (hφroot n)
  have hfRange (n : ℕ) : range (f n) = closedBall (Z (n + 1)).root (r n : ℝ) := by
    rw [show f n = Subtype.val ∘ φ n from rfl, range_comp, (φ n).surjective.range_eq, image_univ]
    exact Subtype.range_coe
  have hfMeasure (n : ℕ) : (Z n).measure.map (f n) =
      (Z (n + 1)).measure.restrict (closedBall (Z (n + 1)).root (r n : ℝ)) := by
    let j : ((Z (n + 1)).toProper.closedBall (r n)) → Z (n + 1) := Subtype.val
    have hj : Measurable j := measurable_subtype_coe
    rw [show f n = j ∘ φ n from rfl,
      ← Measure.map_map hj (φ n).continuous.measurable, hφmeasure n]
    have hM : MeasurableSet (closedBall (Z (n + 1)).root (r n : ℝ)) :=
      isClosed_closedBall.measurableSet
    exact map_comap_subtype_coe hM (Z (n + 1)).measure
  let U := InductiveLimit hf
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let e (n : ℕ) : Z n → U := toInductiveLimit hf n
  have he (n : ℕ) : Isometry (e n) := toInductiveLimit_isometry hf n
  have hComm (n : ℕ) : e (n + 1) ∘ f n = e n := toInductiveLimit_commute hf n
  have hCommAp (n : ℕ) (x : Z n) : e (n + 1) (f n x) = e n x := congrFun (hComm n) x
  let o := e 0 (Z 0).root
  have ho (n : ℕ) : e n (Z n).root = o := by
    induction n with
    | zero => rfl
    | succ n => rw [← hfroot n, hCommAp n, ‹e n (Z n).root = o›]
  let B (n : ℕ) := range (e n)
  have hBcompact (n : ℕ) : IsCompact (B n) := isCompact_range (he n).continuous
  have hBmeas (n : ℕ) : MeasurableSet (B n) := (hBcompact n).isClosed.measurableSet
  have hMono : Monotone B := monotone_nat_of_le_succ fun n => by
    rintro _ ⟨x, rfl⟩
    exact ⟨f n x, hCommAp n x⟩
  have hContain (n : ℕ) : B n ⊆ closedBall o (r n : ℝ) := by
    rintro _ ⟨x, rfl⟩
    exact le_of_eq_of_le (by rw [← ho n, (he n).dist_eq]) (hWithin n x)
  have hShrink (n : ℕ) {x : U} (hx : x ∈ B (n + 1))
      (hBall : x ∈ closedBall o (r n : ℝ)) : x ∈ B n := by
    obtain ⟨y, rfl⟩ := hx
    rw [mem_closedBall, ← ho (n + 1), (he (n + 1)).dist_eq] at hBall
    obtain ⟨z, hz⟩ : y ∈ range (f n) := (hfRange n).symm ▸ hBall
    exact ⟨z, (hCommAp n z).symm.trans (congrArg (e (n + 1)) hz)⟩
  have hCover (x : U) : ∃ n, x ∈ B n := by
    rcases x with ⟨n,x⟩
    exact ⟨n, x, rfl⟩
  have hBall (n : ℕ) : B n = closedBall o (r n : ℝ) := by
    refine (hContain n).antisymm fun x hx => ?_
    obtain ⟨m, hm⟩ := hCover x
    rcases le_total m n with h | h
    · exact hMono h hm
    · suffices ∀ m, n ≤ m → x ∈ B m → x ∈ B n from this m h hm
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact id
      | succ k hk ih =>
        intro hNext
        exact ih (hShrink k hNext (closedBall_subset_closedBall (hR hk) hx))
  let : ProperSpace U := ProperSpace.of_seq_closedBall hUnbounded
    (Eventually.of_forall fun n => hBall n ▸ hBcompact n)
  let ν (n : ℕ) : Measure U := (Z n).measure.map (e n)
  have hν (n : ℕ) : (ν n).restrict (B n) = ν n := by
    dsimp only [ν]
    rw [Measure.restrict_map (he n).continuous.measurable (hBmeas n),
      preimage_range, Measure.restrict_univ]
  have hνcompat (n : ℕ) : (ν (n + 1)).restrict (B n) = ν n := by
    have hPre : (e (n + 1)) ⁻¹' B n = closedBall (Z (n + 1)).root (r n : ℝ) := by
      ext x
      simp only [hBall n, mem_preimage, mem_closedBall, ← ho (n + 1), (he (n + 1)).dist_eq]
    dsimp only [ν]
    rw [Measure.restrict_map (he (n + 1)).continuous.measurable (hBmeas n), hPre,
      ← hfMeasure n,
      Measure.map_map (he (n + 1)).continuous.measurable (hf n).continuous.measurable,
      hComm n]
  obtain ⟨μ, hμ⟩ := exists_measure_of_increasing_restrictions B hBmeas hMono ν hν hνcompat
  have hFiniteB (n : ℕ) : μ (B n) < ∞ := by
    rw [← Measure.restrict_apply_univ, hμ n]
    exact measure_lt_top (ν n) univ
  let : IsLocallyFiniteMeasure μ := ⟨fun x => by
    obtain ⟨n, hn⟩ := (hUnbounded.eventually_gt_atTop (dist x o)).exists
    exact ⟨B n, hBall n ▸ mem_of_superset (isOpen_ball.mem_nhds hn) ball_subset_closedBall,
      hFiniteB n⟩⟩
  let P : ProperPointedMeasured :=
    { Carrier := U, metric := inferInstance, measurable := inferInstance,
      borel := inferInstance, root := o, measure := μ, proper := inferInstance,
      locallyFinite := inferInstance }
  refine ⟨P, fun n => ?_⟩
  let W := P.closedBall (r n)
  let i : W → P := Subtype.val
  let g : Z n → W := fun x => ⟨e n x, hContain n (mem_range_self x)⟩
  have hg : Isometry g := Isometry.of_dist_eq fun x y => (he n).dist_eq x y
  have hSurj : Surjective g := by
    intro y
    obtain ⟨x, hx⟩ : y.val ∈ B n := (hBall n).symm ▸ y.property
    exact ⟨x, Subtype.ext hx⟩
  let G : Z n ≃ᵢ W :=
    { toEquiv := Equiv.ofBijective g ⟨hg.injective, hSurj⟩
      isometry_toFun := hg }
  refine ⟨G, Subtype.ext (ho n), ?_⟩
  have hi : MeasurableEmbedding i :=
    MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  apply hi.map_injective
  rw [Measure.map_map hi.measurable G.continuous.measurable]
  change ν n = ((μ.comap (Subtype.val : W → U)).map Subtype.val)
  rw [map_comap_subtype_coe isClosed_closedBall.measurableSet, ← hBall n, hμ n]

end WP.V5.MeasuredGeometry.PolishConstruction
