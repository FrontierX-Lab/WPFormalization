import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkMirrors

/-! The normalized ordered-pair evolution is independent of the reversing marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set Function
open scoped Topology ContDiff Manifold UpperHalfPlane

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.Geometry.Prestable ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable Physical.Holonomy.Goldman.Periods.Filling
open Surface.Sphere.Monodromy.DiskTurn

namespace Drop

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "R₀" => complexify (WP.dimension g (n + 1))

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.BoundaryRelabelProposal
open Physical Physical.Origin Physical.Surgery Physical.Holonomy.Goldman.Periods Reflection
open WP.V5.Local.MarkedReference Filling.Developing.Mirror

variable {G : CofiniteSurfaceGroup} (Y : PeripheralSystem G.val n)
local notation "W₀" => Deck G.val
local notation "B₀" => BorderedWP.MarkedRepresentation Y 0
variable (e d : MulAut (Deck G.val)) (L K : ℍ ≃ₜ ℍ)
    (hL : ∀ (a : Deck G.val) z, L ((a : PSL2) • z) = (e a : PSL2) • L z)
    (hK : ∀ (a : Deck G.val) z, K ((a : PSL2) • z) = (d a : PSL2) • K z)
    (he : ∀ i, IsConj (Y.generator i)⁻¹ (e (Y.generator i)))
    (hd : ∀ i, IsConj (Y.generator i)⁻¹ (d (Y.generator i)))
    (ho : IsotopicToIdentity (L.trans vertical)) (ho' : IsotopicToIdentity (K.trans vertical))


include hL hK he hd ho ho' in
theorem mirror_switch (κ τ : B₀ → B₀)
    (hk : ∀ (u : B₀) (a : W₀), (κ u).val.hom a = reflectingPSL (u.val.hom (e a)))
    (ht : ∀ (u : B₀) (a : W₀), (τ u).val.hom a = reflectingPSL (u.val.hom (d a))) :
    let M := actualGeometricMarkingGroup Y
    let C := actualBorderedInversePrecompositionAction Y 0 M
    ∃ b : MappingClass Y M, ∀ u : B₀, move Y 0 C b (toMarkedClass (κ u)) = toMarkedClass (τ u) := by
  intro M C
  let f : M.geometricAut :=
    ⟨e⁻¹ * d,(M.geometric_mem _).mpr (mirror_difference Y e d L K hL hK he hd ho ho')⟩
  refine ⟨mappingClassOf Y M f⁻¹,fun u => ?_⟩
  have h := C.on_representatives f⁻¹ (κ u)
  refine h.trans (congrArg (fun r : B₀ => BorderedWP.toMarkedClass r) ?_)
  apply Subtype.ext
  apply congrArg (fun m => FN.Representation.mk (R := G) m)
  apply MonoidHom.ext
  intro a
  change (κ u).val.hom (e.symm (d a)) = (τ u).val.hom a
  rw [hk,ht,e.apply_symm_apply]

local notation "P₀" => actualWPPeripheral g n hr
local notation "G₀" => actualWPReference g n hr
local notation "β" => Deck (Subtype.val (G₀))
local notation "Raw" => BorderedWP.MarkedRepresentation P₀ 0

theorem switched_pair (hs : 2 < 2 * g + (n - 2)) {i j : Fin n} (hij : i ≠ j)
    (r s : MulAut β) (H T : ℍ ≃ₜ ℍ)
    (hH : ∀ (a : β) z, H ((a : PSL2) • z) = (r a : PSL2) • H z)
    (hT : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (hr' : ∀ i, IsConj ((P₀).generator i)⁻¹ (r ((P₀).generator i)))
    (hs' : ∀ i, IsConj ((P₀).generator i)⁻¹ (s ((P₀).generator i)))
    (h₀ : IsotopicToIdentity (H.trans vertical)) (h₂ : IsotopicToIdentity (T.trans vertical))
    (κ τ : Raw → Raw)
    (hk : ∀ (u : Raw) (a : β), (κ u).val.hom a = reflectingPSL (u.val.hom (r a)))
    (ht : ∀ (u : Raw) (a : β), (τ u).val.hom a = reflectingPSL (u.val.hom (s a)))
    (u v : Raw) (h : toMarkedClass (κ v) = pairTurn hr i j 1 (toMarkedClass (κ u))) :
    toMarkedClass (τ v) = pairTurn hr i j 1 (toMarkedClass (τ u)) := by
  let M := actualGeometricMarkingGroup (P₀)
  let C := actualBorderedInversePrecompositionAction (P₀) 0 M
  obtain ⟨b,hb⟩ := mirror_switch (P₀) r s H T hH hT hr' hs' h₀ h₂ κ τ hk ht
  rw [← hb,← hb,h,pairTurn_marking hr hs hij C b]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
