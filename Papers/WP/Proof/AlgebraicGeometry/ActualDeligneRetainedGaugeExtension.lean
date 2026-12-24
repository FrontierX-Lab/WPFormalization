import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedGaugePull

/-! Field extension of a comparison without a predefined choice of chart on the extension. -/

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

variable {V K : Type} [CommRing V] [CommRing K] {g n : ℕ}
    {S T : Scheme.{0}} (F : StableMarkedCurveFamily S g n)
    (G : StableMarkedCurveFamily T g (n + 1))
    (p : pt V ⟶ S) (q : pt V ⟶ T) (t : pt K ⟶ pt V) (k : Fin (n + 1))

local notation "F₀" => cartesianStableFamily F p
local notation "G₀" => cartesianStableFamily G q
local notation "U" => cartesianStableFamily F₀ t
local notation "W" => cartesianStableFamily G₀ t


variable (h : HasFiniteGeometricAutomorphisms (Relative.retained (cartesianStableFamily G q) k))
    (e : cartesianStableFamily F p ≅ kept (cartesianStableFamily G q) k h)
    (hr : 2 < 2 * g + n) (x : TripleFrame F) (v : TripleFrame G)
    (r : unit T ≅ markedCotangent G k)
    {c : Chart (cartesianStableFamily G q) k}
    (z : c.Upgrade h (across (x.read p) e))
local notation "h₁" => stableOver k G₀ t h
local notation "e₁" => liftedIso k G₀ h t e
local notation "τ" => Spec.preimage t

include hr in
theorem value_extension [IsLocalRing V] [Algebra ℂ V] [IsLocalRing K] [Algebra ℂ K] :
    ∃ (h₀ : HasFiniteGeometricAutomorphisms
          (Relative.retained (cartesianStableFamily G (t ≫ q)) k))
      (e₀ : cartesianStableFamily F (t ≫ p) ≅ kept (cartesianStableFamily G (t ≫ q)) k h₀)
      (b : Chart (cartesianStableFamily G (t ≫ q)) k)
      (w : b.Upgrade h₀ (across (x.read (t ≫ p)) e₀)),
      Units.map (τ).hom.toMonoidHom (value F G p q k h e x v r z) =
        value F G (t ≫ p) (t ≫ q) k h₀ e₀ x v r w := by
  have h₀ := change_stable k (direct G q t).symm h₁
  let e₀ := (direct F p t ≪≫ e₁) ≪≫ (oldIso k h₀ h₁ (direct G q t)).symm
  obtain ⟨b⟩ := chart_exists (cartesianStableFamily G (t ≫ q)) k
  obtain ⟨w⟩ := b.upgrade_exists h₀ (across (x.read (t ≫ p)) e₀) hr
  refine ⟨h₀,e₀,b,w,value_pull F G p q t k h e hr x v r z h₀ e₀ ?_ w⟩
  unfold e₀
  rw [Iso.trans_assoc,Iso.symm_self_id,Iso.trans_refl]

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
