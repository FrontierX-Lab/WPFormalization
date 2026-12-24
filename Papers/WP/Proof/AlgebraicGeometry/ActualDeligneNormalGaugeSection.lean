import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedGaugeComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalGauge

/-! The regular comparison unit in all frames on the generic fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.SectionConormal WP.Geometry.Prestable
open ArbitraryLogarithmic

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation

variable {R : Type} [CommRing R]
    {L : Type} [Field L] [Algebra R L]
    {g n : ℕ} {S T : Scheme.{0}} (F : StableMarkedCurveFamily S g n)
    (G : StableMarkedCurveFamily T g (n + 1))
    (p : pt R ⟶ S) (q : pt R ⟶ T) (k : Fin (n + 1))
    (hr : 2 < 2 * g + n) (x : TripleFrame F) (v : TripleFrame G)
    (r : unit T ≅ markedCotangent G k)

local notation "f" => Spec.algebraMap R L
local notation "m" => f ≫ p
local notation "n₀" => f ≫ q
local notation "g₀" => cartesianStableFamily G n₀


variable (h : HasFiniteGeometricAutomorphisms
      (Relative.retained (cartesianStableFamily G (Spec.algebraMap R L ≫ q)) k))
    (e : cartesianStableFamily F (Spec.algebraMap R L ≫ p) ≅
      kept (cartesianStableFamily G (Spec.algebraMap R L ≫ q)) k h)
structure RegularSection where
  coefficient : Rˣ
  at_generic : ∀ {c : Chart g₀ k} {a : Triple (kept g₀ k h)} (w : c.Upgrade h a),
    Units.map (algebraMap R L).toMonoidHom coefficient =
      gauge k h (pulledFrame G n₀ k r) e (v.read n₀) (x.read m) w

include hr in
theorem regularSection_exists [IsIntegrallyClosed R] [Algebra ℂ R] [IsFractionRing R L] :
    Nonempty (RegularSection F G p q k x v r h e) := by
  let _ : Algebra ℂ L := ((algebraMap R L).comp (algebraMap ℂ R)).toAlgebra
  obtain ⟨c⟩ := chart_exists g₀ k
  obtain ⟨z⟩ := c.upgrade_exists h (across (x.read m) e) hr
  obtain ⟨b,hb⟩ := value_regular F G p q k hr x v r h e z
  exact ⟨⟨b,fun w ↦ hb.trans
    (gauge_independent k h hr (pulledFrame G n₀ k r) e (v.read n₀) (x.read m) z w)⟩⟩

variable {K : Type} [Field K] [Algebra ℂ K] (t : pt K ⟶ pt L)

include hr in
theorem RegularSection.lifted [Algebra ℂ L]
    (u : RegularSection F G p q k x v r h e)
    (h₀ : HasFiniteGeometricAutomorphisms
      (Relative.retained (cartesianStableFamily G (t ≫ n₀)) k))
    (e₀ : cartesianStableFamily F (t ≫ m) ≅ kept (cartesianStableFamily G (t ≫ n₀)) k h₀)
    (he : e₀ ≪≫ oldIso k h₀ (stableOver k g₀ t h) (direct G n₀ t) =
      direct F m t ≪≫ liftedIso k g₀ h t e)
    {c : Chart (cartesianStableFamily G (t ≫ n₀)) k}
    {a : Triple (kept (cartesianStableFamily G (t ≫ n₀)) k h₀)}
    (w : c.Upgrade h₀ a) :
    Units.map (Spec.preimage (t ≫ f)).hom.toMonoidHom u.coefficient =
      gauge k h₀ (pulledFrame G (t ≫ n₀) k r) e₀ (v.read (t ≫ n₀)) (x.read (t ≫ m)) w := by
  obtain ⟨b⟩ := chart_exists g₀ k
  obtain ⟨z⟩ := b.upgrade_exists h (across (x.read m) e) hr
  have hu := value_pull F G m n₀ t k h e hr x v r z h₀ e₀ he w
  unfold value at hu
  rw [← u.at_generic z] at hu
  rw [Spec.preimage_comp]
  unfold Spec.algebraMap
  rw [Spec.preimage_map]
  exact hu

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
