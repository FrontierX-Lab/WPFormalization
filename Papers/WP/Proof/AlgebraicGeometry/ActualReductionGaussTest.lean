import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerSpecialPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationPowerUnitContradiction
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationLogarithmicPaths

/-! Extract the geometric test, including both original affine coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedPower

open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
open WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic
open IsLocalRing

variable {V K : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Field K]
    [Algebra V K] [IsFractionRing V K] [IsAlgClosed K] {g n d : ℕ}
    (F G : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)

local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "p" => F.prestable.projection
local notation "q" => G.prestable.projection
local notation "t" => Spec.algebraMap V K
local notation "U" => cartesianStableFamily F t
local notation "W" => cartesianStableFamily G t

theorem reduction_of_gauss_test (a : U ≅ W)
    (h : ∀ (x : power F d) (y : power G d)
       (c : V), c ∈ maximalIdeal V →
       pull G t (pack G y) = algebraMap V K c • forward a (pull F t (pack F x)) →
       ∀ {z : G.prestable.curve} (C : ActualStableGaussCentre K G z)
         (s : Spec (CommRingCat.of C.L) ⟶ (W).prestable.curve)
         (u : Spec (CommRingCat.of C.B) ⟶ F.prestable.curve),
         sourcePoint G t s = Spec.algebraMap C.B C.L ≫ C.b →
         s ≫ (W).prestable.projection = Spec.algebraMap K C.L →
         u ≫ p = Spec.algebraMap V C.B →
         Spec.algebraMap C.B C.L ≫ u = targetPoint F G t a s →
         ∀ (i : Fin (frames G).size) (j : Fin (frames F).size),
           z ∈ chart G i → u (closedPoint C.B) ∈ chart F j →
           ∀ he : C.b ⁻¹ᵁ (⊤ ⊓ chart G i) = ⊤,
           IsUnit (affineTargetSectionMap C.b he (y.val i)) → False) :
    stablePowerReduction F G a d := by
  intro x hx y hy c hc _ he
  by_contra hn
  obtain ⟨x,rfl⟩ := of_piece F hx
  obtain ⟨y,rfl,i,w,hw⟩ := exists_special G hy hn
  obtain ⟨C,hr,hv⟩ := actualStableGaussCentre_exists K G w (y.val i) hw
  let _ : IsProper p := F.prestable.proper
  obtain ⟨s,u,hs,hs',hu,hm⟩ := actualGenericMap_liftAtValuation q p K C.B C.L
    a.inv.iso.hom a.inv.hom_over C.b C.projection
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp
    (show u (closedPoint C.B) ∈ ⨆ j, chart F j from (frames F).covers ▸ Opens.mem_top _)
  exact h x y c hc he C s u hs hs' hu (hm.trans (Category.assoc _ _ _).symm) i j
    ((G.prestable.curve.basicOpen_le _ hw).2) hj hr hv

end WP.AlgebraicGeometry.MarkedCurves.ValuedPower
