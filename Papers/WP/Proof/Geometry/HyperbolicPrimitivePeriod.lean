import Papers.WP.Proof.Geometry.HyperbolicPrimitiveClasses
import Mathlib.Topology.Algebra.Order.Archimedean

noncomputable section

open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicModel.Axial.Periods

open Uniqueness

variable (Γ : Subgroup SL(2, ℝ))

/-- All real shifts of this actual line induced by an element of the given
deck subgroup. This is a subgroup defined by the original action. -/
def shifts (a : ℝ → ℍ) : AddSubgroup ℝ where
  carrier := {q | ∃ γ : Γ, ∀ t, (γ : SL(2, ℝ)) • a t = a (t + q)}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro x y ⟨γ, hγ⟩ ⟨δ, hδ⟩
    refine ⟨γ * δ, fun t => ?_⟩
    change ((γ : SL(2, ℝ)) * (δ : SL(2, ℝ))) • a t = _
    rw [mul_smul]
    rw [hδ, hγ]
    congr 1
    ring
  neg_mem' := by
    rintro q ⟨γ, hγ⟩
    refine ⟨γ⁻¹, fun t => ?_⟩
    apply (isometry_smul ℍ (γ : SL(2, ℝ))).injective
    change (γ : SL(2, ℝ)) • ((γ : SL(2, ℝ))⁻¹ • a t) = _
    dsimp only
    rw [smul_inv_smul, hγ]
    congr 1
    ring

theorem projected_periodic_of_mem_shifts (a : ℝ → ℍ) {q : ℝ} (hq : q ∈ shifts Γ a) :
    Function.Periodic (OrbitSurface.projection Γ ∘ a) q := by
  obtain ⟨γ, hγ⟩ := hq
  intro t
  change OrbitSurface.projection Γ (a (t + q)) = OrbitSurface.projection Γ (a t)
  rw [← hγ]
  exact OrbitSurface.projection_smul Γ γ (a t)

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Every period of the actual projected line lifts to one fixed deck
transformation, by uniqueness of lifts of the real connected parameter line. -/
theorem periodic_iff_mem_shifts (a : ℝ → ℍ) (ha : Continuous a) (q : ℝ) :
    Function.Periodic (OrbitSurface.projection Γ ∘ a) q ↔ q ∈ shifts Γ a := by
  constructor
  · intro hq
    have hzero : OrbitSurface.projection Γ (a 0) = OrbitSurface.projection Γ (a q) := by
      simpa only [Function.comp_apply, zero_add] using (hq 0).symm
    obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hzero
    change (γ : SL(2, ℝ)) • a 0 = a q at hγ
    refine ⟨γ, ?_⟩
    have heq : (fun t => (γ : SL(2, ℝ)) • a t) = (fun t => a (t + q)) := by
      have hcomp : OrbitSurface.projection Γ ∘ (fun t => (γ : SL(2, ℝ)) • a t) =
          OrbitSurface.projection Γ ∘ (fun t => a (t + q)) := by
        funext t
        exact (OrbitSurface.projection_smul Γ γ (a t)).trans (hq t).symm
      exact (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
        ((isometry_smul ℍ (γ : SL(2, ℝ))).continuous.comp ha)
        (ha.comp (continuous_id.add continuous_const)) hcomp 0
          (by simpa only [Function.comp_apply, Pi.add_apply, id_eq, zero_add] using hγ)
    exact congrFun heq
  · exact projected_periodic_of_mem_shifts Γ a

/-- The local isometry of the same quotient excludes arbitrarily small
nonzero deck shifts of a unit-speed line. -/
theorem shifts_isolated_zero (a : ℝ → ℍ) (ha : Isometry a) :
    ∃ r > 0, Disjoint (shifts Γ a : Set ℝ) (Ioo 0 r) := by
  obtain ⟨r, hr, hi⟩ := OrbitSurface.exists_ball_projection_isometry Γ (a 0)
  refine ⟨r, hr, Set.disjoint_left.mpr ?_⟩
  intro q hq hqr
  have hzero : a 0 ∈ Metric.ball (a 0) r := by simpa using hr
  have hqball : a q ∈ Metric.ball (a 0) r := by
    change dist (a q) (a 0) < r
    rw [ha.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hqr.1]
    exact hqr.2
  have hp := projected_periodic_of_mem_shifts Γ a hq 0
  have heq : a q = a 0 := congrArg Subtype.val (hi.injective
    (show OrbitSurface.projection Γ (⟨a q, hqball⟩ : Metric.ball (a 0) r) =
      OrbitSurface.projection Γ (⟨a 0, hzero⟩ : Metric.ball (a 0) r) by simpa using hp))
  have : q = 0 := ha.injective heq
  exact hqr.1.ne' this

/-- A nontrivial periodic actual axis has a positive generator for its entire
deck-shift subgroup. -/
theorem exists_positive_generator (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (hP : 0 < P) (hshift : P ∈ shifts Γ a) :
    ∃ q : ℝ, IsLeast {r : ℝ | r ∈ shifts Γ a ∧ 0 < r} q ∧
      shifts Γ a = AddSubgroup.zmultiples q := by
  obtain ⟨r, hr, hgap⟩ := shifts_isolated_zero Γ a ha
  have hbot : shifts Γ a ≠ ⊥ := by
    intro h
    rw [h] at hshift
    exact hP.ne' (by simpa using hshift)
  obtain ⟨q, hq⟩ := AddSubgroup.exists_isLeast_pos hbot hr hgap
  refine ⟨q, hq, ?_⟩
  rw [AddSubgroup.zmultiples_eq_closure]
  exact AddSubgroup.cyclic_of_min hq

/-- For a primitive actual deck transformation, its geometric period is the
least positive period of the actual projected parametrized curve. -/
theorem primitive_period_isLeast (γ : Γ) (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (hP : 0 < P) (htrans : ∀ t, (γ : SL(2, ℝ)) • a t = a (t + P))
    (hprimitive : ∀ δ : Γ, ∀ m : ℕ, 2 ≤ m → δ ^ m ≠ γ) :
    IsLeast {q : ℝ | 0 < q ∧ Function.Periodic (OrbitSurface.projection Γ ∘ a) q} P := by
  have hshift : P ∈ shifts Γ a := ⟨γ, htrans⟩
  obtain ⟨q, hq, hgen⟩ := exists_positive_generator Γ a ha P hP hshift
  have hPgen := hshift
  rw [hgen, AddSubgroup.mem_zmultiples_iff] at hPgen
  obtain ⟨n, hn⟩ := hPgen
  have hnreal : (n : ℝ) * q = P := by simpa only [zsmul_eq_mul] using hn
  have hnpos : 0 < n := by
    have : (0 : ℝ) < n := by nlinarith only [hnreal, hq.1.2, hP]
    exact_mod_cast this
  lift n to ℕ using hnpos.le
  have hnNat : 0 < n := by exact_mod_cast hnpos
  obtain ⟨δ, hδ⟩ := hq.1.1
  have hroot : δ ^ n = γ := by
    apply IsCancelSMul.right_cancel _ _ (a 0)
    change ((δ : SL(2, ℝ)) ^ n) • a 0 = (γ : SL(2, ℝ)) • a 0
    rw [pow_smul_axis δ a q hδ, htrans]
    congr 1
    simpa using hnreal
  have hnOne : n = 1 := by
    by_contra h
    exact hprimitive δ n (by omega) hroot
  have hqP : q = P := by simpa [hnOne] using hnreal
  refine ⟨⟨hP, projected_periodic_of_mem_shifts Γ a hshift⟩, ?_⟩
  rintro r ⟨hr, hperiod⟩
  rw [← hqP]
  exact hq.2 ⟨(periodic_iff_mem_shifts Γ a ha.continuous r).mp hperiod, hr⟩

/-- The original quotient metric measures every projected unit-speed axis
interval by actual metric variation, without choosing a length field. -/
theorem eVariationOn_projected_isometry (a : ℝ → ℍ) (ha : Isometry a) (s t : ℝ) :
    eVariationOn (OrbitSurface.projection Γ ∘ a) (Icc s t) =
      ENNReal.ofReal (t - s) := by
  apply eVariationOn_eq_of_local_dist
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Function.comp_apply, NNReal.coe_one, one_mul] using
      (OrbitSurface.dist_projection_le Γ (a x) (a y)).trans_eq (ha.dist_eq x y)
  · intro x
    obtain ⟨r, hr, hi⟩ := OrbitSurface.exists_ball_projection_isometry Γ (a x)
    refine ⟨r, hr, ?_⟩
    intro y hy z hz
    have hy' : a y ∈ Metric.ball (a x) r := by
      simpa only [Metric.mem_ball, ha.dist_eq] using hy
    have hz' : a z ∈ Metric.ball (a x) r := by
      simpa only [Metric.mem_ball, ha.dist_eq] using hz
    exact (hi.dist_eq ⟨_, hy'⟩ ⟨_, hz'⟩).trans (ha.dist_eq y z)

end WP.Geometry.HyperbolicModel.Axial.Periods

namespace WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

open WP.External.HyperbolicPacking Axial.Periods

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original PrimitiveAxis period is the least positive period of its
actual projected curve on the original OrbitSurface. -/
theorem primitiveAxis_period_isLeast (u : PrimitiveAxis (DeckGroup Γ) univ) :
    IsLeast {q : ℝ | 0 < q ∧ Function.Periodic (OrbitSurface.projection Γ ∘ u.axis) q}
      u.period := by
  let γ := (deckEquiv Γ).symm u.deck
  have hdeck : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  apply primitive_period_isLeast Γ γ u.axis u.isometry u.period u.period_pos
  · intro t
    have h := u.translates t
    rw [hdeck, deckEquiv_apply] at h
    exact h
  · intro δ m hm heq
    apply u.primitive (deckEquiv Γ δ) m hm
    rw [← map_pow, heq, ← hdeck]

/-- Every real period of an actual primitive geodesic is an integer multiple
of the original axis period, including zero and negative periods. -/
theorem primitiveAxis_periodic_iff (u : PrimitiveAxis (DeckGroup Γ) univ) (q : ℝ) :
    Function.Periodic (OrbitSurface.projection Γ ∘ u.axis) q ↔
      ∃ n : ℤ, q = n * u.period := by
  have hleast := primitiveAxis_period_isLeast Γ u
  have hleastShift : IsLeast {r : ℝ | r ∈ shifts Γ u.axis ∧ 0 < r} u.period := by
    refine ⟨⟨(periodic_iff_mem_shifts Γ u.axis u.isometry.continuous u.period).mp
      hleast.1.2, u.period_pos⟩, ?_⟩
    rintro r ⟨hr, hpos⟩
    exact hleast.2 ⟨hpos, projected_periodic_of_mem_shifts Γ u.axis hr⟩
  have hgen : shifts Γ u.axis = AddSubgroup.zmultiples u.period := by
    rw [AddSubgroup.zmultiples_eq_closure]
    exact AddSubgroup.cyclic_of_min hleastShift
  rw [periodic_iff_mem_shifts Γ u.axis u.isometry.continuous, hgen,
    AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, eq_comm]

/-- A traversal through the least positive period has actual metric length
equal to the primitive-axis period and thus to its trace length. -/
theorem primitiveAxis_eVariationOn (u : PrimitiveAxis (DeckGroup Γ) univ) :
    eVariationOn (OrbitSurface.projection Γ ∘ u.axis) (Icc 0 u.period) =
      ENNReal.ofReal u.period := by
  simpa only [sub_zero] using
    eVariationOn_projected_isometry Γ u.axis u.isometry 0 u.period

/-- Among full positive-period traversals of this actual parametrized curve,
the primitive traversal has least metric variation. This does not assert
minimization over all freely homotopic curves. -/
theorem primitiveAxis_le_periodic_traversal_length
    (u : PrimitiveAxis (DeckGroup Γ) univ) (q : ℝ) (hq : 0 < q)
    (hperiod : Function.Periodic (OrbitSurface.projection Γ ∘ u.axis) q) :
    ENNReal.ofReal u.period ≤
      eVariationOn (OrbitSurface.projection Γ ∘ u.axis) (Icc 0 q) := by
  rw [eVariationOn_projected_isometry Γ u.axis u.isometry, sub_zero]
  exact ENNReal.ofReal_le_ofReal ((primitiveAxis_period_isLeast Γ u).2 ⟨hq, hperiod⟩)

end WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
