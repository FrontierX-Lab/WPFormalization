import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalWallPeriods

/-! A two-generator peripheral cycle is impossible on the positive-dimensional marked slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l

def nonpants {U : Set ℍ} (G : Subgroup SL(2, ℝ))
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U) (x : ℝ) : Prop :=
  ∀ (j k : BoundaryWall U) (y z : ℝ), period o ho j G y → period o ho k G z →
    ∀ u v w : G, same (matrix o ho i u) (diagonal x) →
      same (matrix o ho j v) (diagonal (-y)) → same (matrix o ho k w) (diagonal (-z)) →
      v = w⁻¹ * u → Subgroup.closure ({u, w} : Set G) ≠ ⊤

private theorem closure_image {G H : Type} [Group G] [Group H] (e : G ≃* H) {a b : G}
    (h : Subgroup.closure ({a, b} : Set G) = ⊤) :
    Subgroup.closure ({e a, e b} : Set H) = ⊤ := by
  have he := MonoidHom.map_closure e.toMonoidHom ({a, b} : Set G)
  rw [h, Subgroup.map_top_of_surjective e.toMonoidHom e.surjective, image_pair] at he
  exact he.symm

open WP.V5.Local.Statements

theorem actual_nonpants {g : ℕ} {D : ReferencePants R P g}
    (F : BorderedWP.ClassicalFNCoordinates D L)
    (hL : ∀ i, 0 < L i) (hd : 0 < pantsDimension g n)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C)
    {x : ℝ} (hx : period o ho i l.group x) : nonpants l.group o ho i x := by
  intro j k y z hy hz u v w hu hv hw he h
  have ha := wall_labelled ρ l o ho i hx hu (abs_of_pos hx.1)
  have hb := wall_labelled ρ l o ho k hz hw ((abs_neg z).trans (abs_of_pos hz.1))
  have hc := wall_labelled ρ l o ho j hy hv ((abs_neg y).trans (abs_of_pos hy.1))
  rw [he, map_mul, map_inv] at hc
  exact positive_dimension F hL hd ha hb hc (closure_image _ h)

end WP.Geometry.HyperbolicGaps.Normal
