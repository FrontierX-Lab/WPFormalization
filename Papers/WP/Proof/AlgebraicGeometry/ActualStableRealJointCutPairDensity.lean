import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutClipped
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairOpen

/-! Only the short waists must occur simultaneously in the pants decomposition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint

namespace Holonomy.Goldman.Periods

variable {g n : ℕ} {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)
  {x : RealModel (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z" => coords F ∘ m
local notation "d₀" => WP.dimension g n
open Origin

open Surgery

variable {κ : Type} [Fintype κ]

theorem pair_clipped_density (h : ContDiffAt ℝ 1 (Z) x) (Ω : Alt d₀ 2)
    (he : ∀ v w, Ω ![v, w] = cuffPairing F m x v w)
    (p q : κ → Fin n) (a δ : κ → ℝ) (hδ : ∀ i, 0 < δ i) (T : Finset κ)
    (I : T ↪ Fin d₀) (y : BorderedWP.Moduli P L)
    (hT : ∀ i : T, cuff D (I i) (m x) ^ 2 / 2 = pairMoment (p i) (q i) y)
    (ho : ∀ i, i ∉ T → a i ≤ pairMoment (p i) (q i) y) :
    liouville (clipped F m x Ω I (fun i => a i) (fun i => δ i)) =
      mask a δ (fun i => pairMoment (p i) (q i)) y * liouville Ω := by
  rw [clipped_density F h Ω he I _ _ (fun i => hδ i)]
  apply congrArg (· * liouville Ω)
  let f : κ → ℝ := fun i => factor (a i) (δ i) (pairMoment (p i) (q i) y)
  change _ = ∏ i, f i
  have hu : ∏ i ∈ T, f i = ∏ i, f i := Finset.prod_subset (Finset.subset_univ T)
    (fun i _ hi => (correction_zero (hδ i) (ho i hi)).2)
  rw [← hu, Finset.prod_subtype T (p := fun i => i ∈ T) (fun _ => Iff.rfl)]
  exact Finset.prod_congr rfl fun i _ =>
    congrArg (factor (a i) (δ i)) (hT i)

end Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
