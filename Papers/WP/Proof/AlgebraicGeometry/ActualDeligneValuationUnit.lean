import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationGaugeEquality

/-! The direct generic comparison is an integral unit at every valuation. -/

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

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
    {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]
    {g n : ℕ}
    {S T : Scheme.{0}} (F : StableMarkedCurveFamily S g n)
    (G : StableMarkedCurveFamily T g (n + 1))
    (p : pt V ⟶ S) (q : pt V ⟶ T) (k : Fin (n + 1))

local notation "t" => Spec.map (CommRingCat.ofHom (algebraMap V K))
local notation "F₀" => cartesianStableFamily F p
local notation "G₀" => cartesianStableFamily G q
local notation "U" => cartesianStableFamily F₀ t
local notation "W" => cartesianStableFamily G₀ t

variable (hr : 2 < 2 * g + n) (x : TripleFrame F) (v : TripleFrame G)
    (r : unit T ≅ markedCotangent G k)

include hr in
theorem gauge_unit
    (h₀ : HasFiniteGeometricAutomorphisms (Relative.retained (cartesianStableFamily G (t ≫ q)) k))
    (e₀ : cartesianStableFamily F (t ≫ p) ≅ kept (cartesianStableFamily G (t ≫ q)) k h₀)
    {b₀ : Chart (cartesianStableFamily G (t ≫ q)) k}
    {y₀ : Triple (kept (cartesianStableFamily G (t ≫ q)) k h₀)}
    (z₀ : b₀.Upgrade h₀ y₀) :
    ∃ w : Vˣ, Units.map (algebraMap V K).toMonoidHom w =
      gauge k h₀ (pulledFrame G (t ≫ q) k r) e₀ (v.read (t ≫ q)) (x.read (t ≫ p)) z₀ := by
  let _ : Algebra ℂ K := ((algebraMap V K).comp (algebraMap ℂ V)).toAlgebra
  have h := change_stable k (direct G q t) h₀
  let e := (direct F p t).symm ≪≫ e₀ ≪≫ oldIso k h₀ h (direct G q t)
  have he : e₀ ≪≫ oldIso k h₀ h (direct G q t) = direct F p t ≪≫ e := by
    unfold e
    rw [Iso.self_symm_id_assoc]
  obtain ⟨c⟩ := chart_exists G₀ k
  obtain ⟨a⟩ := integral_triple_exists F₀ G₀ k h e hr c (x.read p)
  have hs := integralGauge_eq F G p q t k h e hr x v r c a h₀ e₀ z₀ he
  rw [Spec.preimage_map] at hs
  exact ⟨_,hs⟩

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
