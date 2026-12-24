import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.PeriodicFibers

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.RootedGeodesics

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking
open WP.V5.Local.ConformalWitness.IntersectionCandidate

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

/-- The actual primitive projected axis has its original geometric period. -/
theorem primitive_axis_periodic (u : PrimitiveAxis (DeckGroup Gamma) univ) :
    Function.Periodic (OrbitSurface.projection Gamma ∘ u.axis) u.period :=
  (primitiveAxis_periodic_iff Gamma u u.period).mpr ⟨1, by simp⟩

omit [DiscreteTopology Gamma] in
/-- The SAME original subgroup element translates the original primitive
axis through its original geometric period, on EVERY real parameter. -/
theorem primitive_axis_translate (u : PrimitiveAxis (DeckGroup Gamma) univ) (r : ℝ) :
    (((deckEquiv Gamma).symm u.deck : Gamma) : SL(2, ℝ)) • u.axis r =
      u.axis (r + u.period) := by
  have h := u.translates r
  have hd : u.deck = deckEquiv Gamma ((deckEquiv Gamma).symm u.deck) :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  rw [hd, deckEquiv_apply] at h
  exact h

omit [DiscreteTopology Gamma] in
/-- Simplicity of the original normalized loop implies actual injectivity
on the original half-open ARCLENGTH interval. -/
theorem primitive_axis_injOn (u : PrimitiveAxis (DeckGroup Gamma) univ)
    (hs : (FreeLoops.primitiveLoop Gamma u).Simple) :
    InjOn (OrbitSurface.projection Gamma ∘ u.axis) (Ico 0 u.period) := by
  intro s hs' t ht' he
  have hsp : s / u.period ∈ Ico 0 1 :=
    ⟨div_nonneg hs'.1 u.period_pos.le, (div_lt_one u.period_pos).mpr hs'.2⟩
  have htp : t / u.period ∈ Ico 0 1 :=
    ⟨div_nonneg ht'.1 u.period_pos.le, (div_lt_one u.period_pos).mpr ht'.2⟩
  let a : unitInterval := ⟨s / u.period, hsp.1, hsp.2.le⟩
  let b : unitInterval := ⟨t / u.period, htp.1, htp.2.le⟩
  have he' : (FreeLoops.primitiveLoop Gamma u).map a =
      (FreeLoops.primitiveLoop Gamma u).map b := by
    change OrbitSurface.projection Gamma (u.axis (s / u.period * u.period)) =
      OrbitSurface.projection Gamma (u.axis (t / u.period * u.period))
    simpa only [Function.comp_apply, div_mul_cancel₀ _ u.period_pos.ne'] using he
  have hab := hs hsp htp he'
  have hv := congrArg (fun z : unitInterval => (z : ℝ) * u.period) hab
  simpa only [a, b, div_mul_cancel₀ _ u.period_pos.ne'] using hv

/-- Every real point of the projected original axis belongs to its SAME
original closed-loop trace, with its actual real parameter supplied. -/
theorem primitive_axis_mem_trace (u : PrimitiveAxis (DeckGroup Gamma) univ) (x : ℝ) :
    OrbitSurface.projection Gamma (u.axis x) ∈ (FreeLoops.primitiveLoop Gamma u).trace := by
  let r := toIcoMod u.period_pos 0 x
  have hr : r ∈ Ico 0 u.period := by
    simpa only [zero_add] using toIcoMod_mem_Ico u.period_pos 0 x
  let a : unitInterval := ⟨r / u.period, div_nonneg hr.1 u.period_pos.le,
    ((div_lt_one u.period_pos).mpr hr.2).le⟩
  refine ⟨a, ?_⟩
  change OrbitSurface.projection Gamma (u.axis (r / u.period * u.period)) = _
  rw [div_mul_cancel₀ _ u.period_pos.ne']
  exact periodic_toIcoMod u.period_pos (primitive_axis_periodic Gamma u) x

/-- The actual unique crossing chooses TWO genuine covering parameters and
ONE actual deck element. After shifting and translating, the same axes meet
at zero and every closed-period self/cross fiber is proved, not postulated. -/
theorem primitive_crossing_aligned_parameters
    (u v : PrimitiveAxis (DeckGroup Gamma) univ)
    (hu : (FreeLoops.primitiveLoop Gamma u).Simple)
    (hv : (FreeLoops.primitiveLoop Gamma v).Simple)
    (hc : SingleCrossing (FreeLoops.primitiveLoop Gamma u) (FreeLoops.primitiveLoop Gamma v)) :
    ∃ (s t : ℝ) (delta : Gamma),
      (delta : SL(2, ℝ)) • u.axis s = v.axis t ∧
      u.axis s = (delta⁻¹ : Gamma) • v.axis t ∧
      (∀ x y : ℝ, x ∈ Icc 0 u.period → y ∈ Icc 0 u.period →
        OrbitSurface.projection Gamma (u.axis (s + x)) =
          OrbitSurface.projection Gamma (u.axis (s + y)) →
        x = y ∨ (x = 0 ∧ y = u.period) ∨ (x = u.period ∧ y = 0)) ∧
      (∀ x y : ℝ, x ∈ Icc 0 v.period → y ∈ Icc 0 v.period →
        OrbitSurface.projection Gamma ((delta⁻¹ : Gamma) • v.axis (t + x)) =
          OrbitSurface.projection Gamma ((delta⁻¹ : Gamma) • v.axis (t + y)) →
        x = y ∨ (x = 0 ∧ y = v.period) ∨ (x = v.period ∧ y = 0)) ∧
      (∀ x y : ℝ, x ∈ Icc 0 u.period → y ∈ Icc 0 v.period →
        OrbitSurface.projection Gamma (u.axis (s + x)) =
          OrbitSurface.projection Gamma ((delta⁻¹ : Gamma) • v.axis (t + y)) →
        (x = 0 ∨ x = u.period) ∧ (y = 0 ∨ y = v.period)) := by
  obtain ⟨p, hint, _⟩ := hc
  have hp : p ∈ (FreeLoops.primitiveLoop Gamma u).trace ∩
      (FreeLoops.primitiveLoop Gamma v).trace := by rw [hint]; exact mem_singleton p
  obtain ⟨a, ha⟩ := hp.1
  obtain ⟨b, hb⟩ := hp.2
  let s := (a : ℝ) * u.period
  let t := (b : ℝ) * v.period
  have hsu : OrbitSurface.projection Gamma (u.axis s) = p := ha
  have htv : OrbitSurface.projection Gamma (v.axis t) = p := hb
  obtain ⟨delta, hd⟩ := (OrbitSurface.projection_eq_iff Gamma _ _).mp (hsu.trans htv.symm)
  refine ⟨s, t, delta, hd, ?_, ?_, ?_, ?_⟩
  · simpa only [inv_smul_smul] using congrArg (fun z : ℍ => (delta⁻¹ : Gamma) • z) hd
  · exact fun x y hx hy he => periodic_shift_closed_fibers u.period_pos
      (primitive_axis_periodic Gamma u) (primitive_axis_injOn Gamma u hu) s x y hx hy he
  · intro x y hx hy he
    simp only [OrbitSurface.projection_smul] at he
    exact periodic_shift_closed_fibers v.period_pos
      (primitive_axis_periodic Gamma v) (primitive_axis_injOn Gamma v hv) t x y hx hy he
  · intro x y hx hy he
    simp only [OrbitSurface.projection_smul] at he
    have hxp : OrbitSurface.projection Gamma (u.axis (s + x)) = p := by
      apply mem_singleton_iff.mp
      rw [← hint]
      exact ⟨primitive_axis_mem_trace Gamma u _, he ▸ primitive_axis_mem_trace Gamma v _⟩
    have hyp : OrbitSurface.projection Gamma (v.axis (t + y)) = p := he.symm.trans hxp
    have hux := periodic_shift_closed_fibers u.period_pos
      (primitive_axis_periodic Gamma u) (primitive_axis_injOn Gamma u hu) s x 0 hx
      ⟨le_rfl, u.period_pos.le⟩ (by simpa only [Function.comp_apply, add_zero] using hxp.trans hsu.symm)
    have hvy := periodic_shift_closed_fibers v.period_pos
      (primitive_axis_periodic Gamma v) (primitive_axis_injOn Gamma v hv) t y 0 hy
      ⟨le_rfl, v.period_pos.le⟩ (by simpa only [Function.comp_apply, add_zero] using hyp.trans htv.symm)
    constructor
    · rcases hux with h | h | h
      · exact Or.inl h
      · exact Or.inl h.1
      · exact Or.inr h.1
    · rcases hvy with h | h | h
      · exact Or.inl h
      · exact Or.inl h.1
      · exact Or.inr h.1

end WP.V5.Local.ConformalWitness.RootedGeodesics
