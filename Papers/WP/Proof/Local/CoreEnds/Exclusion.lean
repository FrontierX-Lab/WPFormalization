import Papers.WP.Proof.Local.CoreEnds.Classical

/-! The short four-word exclusion is a PROOF. The only new deferred input
is generic ordinary physical core/end classification, not this conclusion. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.CoreEnds
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.RankTwo
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover

-- Keep the original effective action in the peripheral inheritance telescope.
local infixr:73 " •₀ " =>
  HSMul.hSMul (self := @instHSMul PSL2 ℍ psl2MulAction.toSMul)

/-- Own algebraic deduction on the same actual group and its actual end
catalog. Product and inverse-product are group elements, not free labels. -/
theorem generating_pair_not_all_core_peripheral (Gamma : SurfaceGroup) (a b : Deck Gamma)
    (hgen : Subgroup.closure ({a,b} : Set (Deck Gamma)) = ⊤) (hn : ¬Commute a b)
    (ha : CorePeripheral Gamma a) (hb : CorePeripheral Gamma b)
    (hab : CorePeripheral Gamma (a*b)) (habInv : CorePeripheral Gamma (a*b⁻¹)) : False := by
  rcases Classical.two_generator_core_marking Gamma a b hgen hn with hP | hP
  · obtain ⟨P⟩ := hP
    exact pants_products_not_all_peripheral P.h1 a b hgen
      (pants_peripheral_h1 Gamma P a ha) (pants_peripheral_h1 Gamma P b hb)
      (pants_peripheral_h1 Gamma P (a*b) hab) (pants_peripheral_h1 Gamma P (a*b⁻¹) habInv)
  · obtain ⟨P⟩ := hP
    exact zero_generator_coords_impossible P.h1 a b hgen
      (torus_peripheral_h1 Gamma P a ha) (torus_peripheral_h1 Gamma P b hb)

/-- No generation/independence premise is reintroduced for L=<a,b>. -/
theorem actual_pair_not_all_core_peripheral (Gamma : SurfaceGroup) (a b : Deck Gamma)
    (hn : ¬Commute a b)
    (ha : CorePeripheral (twoGeneratorSurface Gamma a b) (leftGenerator Gamma a b))
    (hb : CorePeripheral (twoGeneratorSurface Gamma a b) (rightGenerator Gamma a b))
    (hab : CorePeripheral (twoGeneratorSurface Gamma a b)
      ((leftGenerator Gamma a b)*(rightGenerator Gamma a b)))
    (habInv : CorePeripheral (twoGeneratorSurface Gamma a b)
      ((leftGenerator Gamma a b)*(rightGenerator Gamma a b)⁻¹)) : False :=
  generating_pair_not_all_core_peripheral _ _ _ (generators_generate Gamma a b)
    (generators_noncommute Gamma a b hn) ha hb hab habInv

/-- Physical ambient peripheral predicate, before passing to the cover. -/
def AmbientPeripheral (C : Set ℍ) (g : PSL2) : Prop :=
  (IsAxial g ∧ axisSet g ⊆ frontier C) ∨ (g ≠ 1 ∧ ¬IsAxial g)

theorem ambient_peripheral_to_core (Gamma : SurfaceGroup) (C : Set ℍ)
    (hc : IsClosed C) (hconv : WP.External.ShortSupportingPieceGeometry.geodesicallyConvex C)
    (hne : C.Nonempty) (hinv : ∀ g : Deck Gamma, ∀ z ∈ C, (g : PSL2) •₀ z ∈ C)
    (g : Deck Gamma) (hg : AmbientPeripheral C (g : PSL2)) : CorePeripheral Gamma g := by
  rcases hg with ⟨hax,hfront⟩ | ⟨hni,hna⟩
  · exact Or.inl ⟨hax, axis_frontier_core_of_invariant_convex Gamma.val.group C
      hc hconv hne hinv g g.property hax hfront⟩
  · exact Or.inr ⟨fun he => hni (congrArg (fun x : Deck Gamma => (x : PSL2)) he),hna⟩

/-- The actual convex-cover/peripheral inheritance and the proved H1
obstruction together exclude all four physical ambient peripheral words. -/
theorem actual_pair_not_all_ambient_peripheral (Gamma : SurfaceGroup) (a b : Deck Gamma)
    (C : Set ℍ) (hc : IsClosed C)
    (hconv : WP.External.ShortSupportingPieceGeometry.geodesicallyConvex C) (hne : C.Nonempty)
    (hinv : ∀ g : Deck (twoGeneratorSurface Gamma a b), ∀ z ∈ C, (g : PSL2) •₀ z ∈ C)
    (hn : ¬Commute a b)
    (ha : AmbientPeripheral C (a : PSL2)) (hb : AmbientPeripheral C (b : PSL2))
    (hab : AmbientPeripheral C ((a : PSL2)*(b : PSL2)))
    (habInv : AmbientPeripheral C ((a : PSL2)*(b : PSL2)⁻¹)) : False := by
  let L := twoGeneratorSurface Gamma a b
  exact actual_pair_not_all_core_peripheral Gamma a b hn
    (ambient_peripheral_to_core L C hc hconv hne hinv (leftGenerator Gamma a b) ha)
    (ambient_peripheral_to_core L C hc hconv hne hinv (rightGenerator Gamma a b) hb)
    (ambient_peripheral_to_core L C hc hconv hne hinv
      ((leftGenerator Gamma a b)*(rightGenerator Gamma a b)) hab)
    (ambient_peripheral_to_core L C hc hconv hne hinv
      ((leftGenerator Gamma a b)*(rightGenerator Gamma a b)⁻¹) habInv)

end WP.V5.Local.CoreEnds
