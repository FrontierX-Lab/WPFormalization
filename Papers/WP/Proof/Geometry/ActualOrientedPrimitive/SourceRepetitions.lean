import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Heat
import Papers.WP.Proof.Geometry.HyperbolicPrimitivePeriod
import Papers.WP.Proof.Spectral.RegularizedHeatSource.CompactRepetitions
import Mathlib.Analysis.Normed.Group.Bounded

/-! Actual original-group powers and weak source tests on the same primitive
quotient. Repetitions are genuine deck powers, not independent labels with a
postulated length. Finite support is derived from the test's support bound. -/
noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.Geometry.ActualOrientedPrimitive
open WP.External.HyperbolicPacking
open HyperbolicModel HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Stage1.OrbitalGaussian WP.V5.Stage1.RegularizedHeat

variable (Γ : Subgroup SL(2, ℝ))

/-- A genuine original raw axis representing the oriented conjugacy class. -/
def rawRepresentative (u : Primitive Γ) : PrimitiveAxis (DeckGroup Γ) univ := u.out

theorem rawRepresentative_class (u : Primitive Γ) : classOf Γ (rawRepresentative Γ u) = u :=
  Quotient.out_eq u

variable [hfree : IsCancelSMul Γ ℍ]

theorem rawRepresentative_period (u : Primitive Γ) :
    (rawRepresentative Γ u).period = length Γ u := by
  calc
    _ = length Γ (classOf Γ (rawRepresentative Γ u)) := (length_classOf Γ _).symm
    _ = _ := congrArg (length Γ) (rawRepresentative_class Γ u)

/-- The actual element of the ORIGINAL group, recovered through deckEquiv. -/
def deckElement (u : Primitive Γ) : Γ := (deckEquiv Γ).symm (rawRepresentative Γ u).deck

lemma deckElement_translates (u : Primitive Γ) (t : ℝ) :
    (deckElement Γ u : SL(2, ℝ)) • (rawRepresentative Γ u).axis t =
      (rawRepresentative Γ u).axis (t + length Γ u) := by
  have hd : (rawRepresentative Γ u).deck = deckEquiv Γ (deckElement Γ u) :=
    ((deckEquiv Γ).apply_symm_apply _).symm
  have h := (rawRepresentative Γ u).translates t
  rw [hd, deckEquiv_apply, rawRepresentative_period] at h
  exact h

/-- The repetition index n means the literal group power gamma^(n+1). -/
theorem positive_power_translates (u : Primitive Γ) (n : ℕ) (t : ℝ) :
    ((deckElement Γ u ^ (n + 1) : Γ) : SL(2, ℝ)) • (rawRepresentative Γ u).axis t =
      (rawRepresentative Γ u).axis (t + ((n : ℝ) + 1) * length Γ u) := by
  simpa only [Subgroup.coe_pow, Nat.cast_add, Nat.cast_one] using
    Axial.Uniqueness.pow_smul_axis (deckElement Γ u : SL(2, ℝ))
      (rawRepresentative Γ u).axis (length Γ u) (deckElement_translates Γ u) (n + 1) t

/-- No positive repetition accidentally becomes the identity deck element. -/
theorem positive_power_ne_one (u : Primitive Γ) (n : ℕ) : deckElement Γ u ^ (n + 1) ≠ 1 := by
  intro h
  have ht := positive_power_translates Γ u n 0
  rw [h] at ht
  simp only [Subgroup.coe_one, one_smul, zero_add] at ht
  have hparam := (rawRepresentative Γ u).isometry.injective ht
  have hlen := length_pos Γ u
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  nlinarith

/-- The full projected actual axis is periodic under every positive power. -/
theorem positive_power_projected_periodic (u : Primitive Γ) (n : ℕ) :
    Function.Periodic (OrbitSurface.projection Γ ∘ (rawRepresentative Γ u).axis)
      (((n : ℝ) + 1) * length Γ u) := by
  intro t
  change OrbitSurface.projection Γ ((rawRepresentative Γ u).axis
    (t + ((n : ℝ) + 1) * length Γ u)) = _
  rw [← positive_power_translates Γ u n t]
  exact OrbitSurface.projection_smul Γ (deckElement Γ u ^ (n + 1)) _

/-- The whole projected trace of the chosen raw representative is the same
actual trace on the existing unoriented quotient. -/
theorem rawRepresentative_trace (u : Primitive Γ) :
    OrbitSurface.projection Γ '' range (rawRepresentative Γ u).axis = trace Γ u := by
  calc
    _ = trace Γ (classOf Γ (rawRepresentative Γ u)) := (trace_classOf Γ _).symm
    _ = _ := congrArg (trace Γ) (rawRepresentative_class Γ u)

variable [hdiscrete : DiscreteTopology Γ]

/-- The length n+1 times ell is the actual metric variation of that entire
positive-power traversal on the SAME surface, not a new length field. -/
theorem positive_power_traversal_variation (u : Primitive Γ) (n : ℕ) :
    eVariationOn (OrbitSurface.projection Γ ∘ (rawRepresentative Γ u).axis)
      (Icc 0 (((n : ℝ) + 1) * length Γ u)) =
      ENNReal.ofReal (((n : ℝ) + 1) * length Γ u) := by
  simpa only [sub_zero] using Axial.Periods.eVariationOn_projected_isometry Γ
    (rawRepresentative Γ u).axis (rawRepresentative Γ u).isometry 0
    (((n : ℝ) + 1) * length Γ u)

/-- Any complex source test vanishing above T has an absolutely summable
full repetition series: its support lies in the existing exact finite catalogue. -/
theorem bounded_support_unoriented_summable (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (T : ℝ) (hT : 0 ≤ T) (H : ℝ → ℂ) (hH : ∀ v : ℝ, T < v → H v = 0) :
    Summable (fun p : Classes.Primitive Γ × ℕ => ‖unorientedRepetition Γ H p.1 p.2‖) := by
  apply summable_of_ne_finset_zero (s := actualRepetitions Γ hf T)
  intro p hp
  have ht : T < ((p.2 : ℝ) + 1) * Classes.length Γ p.1 :=
    lt_of_not_ge (fun h => hp ((mem_actualRepetitions Γ hf T hT p.1 p.2).mpr h))
  simp only [unorientedRepetition, hH _ ht, mul_zero, norm_zero]

/-- The source's weak bounded-support H interface is an exact full oriented
series. The finite sum below equals the infinite series because all omitted
terms are proved zero by hH, not because repetitions were dropped. -/
theorem bounded_support_oriented_source (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (T : ℝ) (hT : 0 ≤ T) (H : ℝ → ℂ) (hH : ∀ v : ℝ, T < v → H v = 0) :
    Summable (fun p : Primitive Γ × ℕ => ‖orientedRepetition Γ H p.1 p.2‖) ∧
    (∑' p : Primitive Γ × ℕ, orientedRepetition Γ H p.1 p.2) =
      ∑ p ∈ actualRepetitions Γ hf T, unorientedRepetition Γ H p.1 p.2 := by
  have hs := bounded_support_unoriented_summable Γ hf T hT H hH
  refine ⟨oriented_repetitions_summable Γ H hs, ?_⟩
  rw [oriented_orbital_eq_unoriented Γ H hs]
  apply tsum_eq_sum
  intro p hp
  have ht : T < ((p.2 : ℝ) + 1) * Classes.length Γ p.1 :=
    lt_of_not_ge (fun h => hp ((mem_actualRepetitions Γ hf T hT p.1 p.2).mpr h))
  simp only [unorientedRepetition, hH _ ht, mul_zero]

/-- In particular the original REAL source orbital test has precisely its
1/(2*sinh) oriented normalization and 1/sinh unoriented normalization. -/
theorem bounded_support_real_source (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (T : ℝ) (hT : 0 ≤ T) (H : ℝ → ℝ) (hH : ∀ v : ℝ, T < v → H v = 0) :
    (∑' p : Primitive Γ × ℕ,
      length Γ p.1 / (2 * Real.sinh ((((p.2 : ℝ) + 1) * length Γ p.1) / 2)) *
        H (((p.2 : ℝ) + 1) * length Γ p.1)) =
    ∑' p : Classes.Primitive Γ × ℕ,
      Classes.length Γ p.1 / Real.sinh ((((p.2 : ℝ) + 1) * Classes.length Γ p.1) / 2) *
        H (((p.2 : ℝ) + 1) * Classes.length Γ p.1) := by
  have hs := bounded_support_unoriented_summable Γ hf T hT (fun v => (H v : ℂ))
    (by intro v hv; simp only [hH v hv, Complex.ofReal_zero])
  have he := oriented_orbital_eq_unoriented Γ (fun v => (H v : ℂ)) hs
  apply Complex.ofReal_injective
  simpa [Complex.ofReal_tsum, orientedRepetition, unorientedRepetition] using he

/-- The usual compact-support source interface supplies its own length bound;
no continuity, smoothness, symmetry or summability field is required. -/
theorem compact_support_oriented_source (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (H : ℝ → ℂ) (hH : HasCompactSupport H) :
    Summable (fun p : Primitive Γ × ℕ => ‖orientedRepetition Γ H p.1 p.2‖) ∧
    (∑' p : Primitive Γ × ℕ, orientedRepetition Γ H p.1 p.2) =
      ∑' p : Classes.Primitive Γ × ℕ, unorientedRepetition Γ H p.1 p.2 := by
  obtain ⟨T, hT, hb⟩ := hH.exists_pos_le_norm
  have hvanish (v : ℝ) (hv : T < v) : H v = 0 := by
    apply hb v
    simpa only [Real.norm_eq_abs] using hv.le.trans (le_abs_self v)
  have hs := bounded_support_unoriented_summable Γ hf T hT.le H hvanish
  exact ⟨oriented_repetitions_summable Γ H hs, oriented_orbital_eq_unoriented Γ H hs⟩

/-- The original real compact test, in its literal real source normalization. -/
theorem compact_support_real_source (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (H : ℝ → ℝ) (hH : HasCompactSupport H) :
    (∑' p : Primitive Γ × ℕ,
      length Γ p.1 / (2 * Real.sinh ((((p.2 : ℝ) + 1) * length Γ p.1) / 2)) *
        H (((p.2 : ℝ) + 1) * length Γ p.1)) =
    ∑' p : Classes.Primitive Γ × ℕ,
      Classes.length Γ p.1 / Real.sinh ((((p.2 : ℝ) + 1) * Classes.length Γ p.1) / 2) *
        H (((p.2 : ℝ) + 1) * Classes.length Γ p.1) := by
  obtain ⟨T, hT, hb⟩ := hH.exists_pos_le_norm
  apply bounded_support_real_source Γ hf T hT.le H
  intro v hv
  apply hb v
  simpa only [Real.norm_eq_abs] using hv.le.trans (le_abs_self v)

end WP.Geometry.ActualOrientedPrimitive
