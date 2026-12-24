import Papers.WP.Proof.Local.WordMinimum.Catalogue

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.WordMinimum
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.V5.Stage1

/-- The literal full upstairs graph of actual axial words and all their
actual deck translates. It has no root choice, spin choice or primitive
class representative in its definition. -/
def wordGraph (Gamma : SurfaceGroup) (W : Finset PSL2) : Set ℍ :=
  ⋃ w : axialWords W, ⋃ g : Deck Gamma, (fun z : ℍ => (g : PSL2) • z) '' axisSet w.val

theorem wordGraph_empty (Gamma : SurfaceGroup) : wordGraph Gamma ∅ = ∅ := by
  ext x
  simp only [wordGraph,axialWords]
  simp

/-- The chosen native finite primitive catalogue has EXACTLY the original
word graph upstairs. Deduplicating a free-homotopy class has not discarded
any actual based deck translate or changed a component. -/
theorem wordCatalogue_upstairs_eq (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (W : Finset PSL2) (D : WordRootFamily Gamma W) :
    upstairsCut l.group (wordCatalogue Gamma l W D) = wordGraph Gamma W := by
  change OrbitSurface.projection l.group ⁻¹' cutTrace l.group (wordCatalogue Gamma l W D) = _
  rw [wordCatalogue_cutTrace]
  ext x
  constructor
  · intro hx
    obtain ⟨w,y,hy,he⟩ := mem_iUnion.mp hx
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff l.group y x).mp he
    refine mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨l.equivalence a,y,hy,?_⟩⟩
    change (l.equivalence a : PSL2) • y=x
    rw [CoherentLift.lift_action]
    exact ha
  · intro hx
    obtain ⟨w,hx⟩ := mem_iUnion.mp hx
    obtain ⟨g,y,hy,hgx⟩ := mem_iUnion.mp hx
    let a := l.equivalence.symm g
    have ha : (a : SL(2,ℝ)) • y=x := by
      rw [←CoherentLift.lift_action (Deck Gamma) l a]
      simpa only [a,MulEquiv.apply_symm_apply] using hgx
    exact mem_iUnion.mpr ⟨w,y,hy,(OrbitSurface.projection_eq_iff l.group y x).mpr ⟨a,ha⟩⟩

/-- The graph equality holds for every valid root family; no measurable
selection of primitive roots is needed by this geometric identification. -/
theorem wordCatalogue_upstairs_independent (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (W : Finset PSL2) (D E : WordRootFamily Gamma W) :
    upstairsCut l.group (wordCatalogue Gamma l W D) =
      upstairsCut l.group (wordCatalogue Gamma l W E) := by
  rw [wordCatalogue_upstairs_eq,wordCatalogue_upstairs_eq]

end WP.V5.Local.WordMinimum
