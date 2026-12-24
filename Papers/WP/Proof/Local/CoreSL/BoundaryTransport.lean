import Papers.WP.Proof.Local.CoreSL.CoreBoundary

/-! Exact actual SL-to-PSL transport of physical primitive boundary circles.
This is a proved constructor, not an assertion that the input catalog exists. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreSL
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) [IsCancelSMul l.group ℍ]
  (C : Set ℍ) (he : C=CoreCover.coreDomain Gamma.val.group) {k : ℕ}
  (r : Fin k → PrimitiveAxis (DeckGroup l.group) univ)
  (hfr : ∀ i, range (r i).axis ⊆ _root_.frontier C)

/-- A literal point on each actual physical boundary axis. -/
def axisBoundaryPoint (i : Fin k) : PhysicalBoundary l.group C :=
  ⟨OrbitSurface.projection l.group ((r i).axis 0),(r i).axis 0,hfr i ⟨0,rfl⟩,rfl⟩

/-- Transport of the COMPLETE physical SL boundary catalog to the same
actual PSL group. Boundary components are never identified by ambient shadow. -/
def boundarySystemOfSL
    (hbij : Function.Bijective (fun i => ConnectedComponents.mk (axisBoundaryPoint Gamma l C r hfr i)))
    (htrace : ∀ (i : Fin k) (p : PhysicalBoundary l.group C),
      p.val ∈ OrbitSurface.projection l.group '' range (r i).axis ↔
        ConnectedComponents.mk p=ConnectedComponents.mk (axisBoundaryPoint Gamma l C r hfr i)) :
    BoundarySystem Gamma k where
  axis i := axisToPSL Gamma l (r i)
  frontier i := by
    change range (r i).axis ⊆ _
    simpa only [he] using hfr i
  components := by
    let E := physicalCoreHomeomorph Gamma l C he
    let e := componentEquiv E
    have hh := e.bijective.comp hbij
    exact hh
  trace_component i p := by
    let E := physicalCoreHomeomorph Gamma l C he
    let e := componentEquiv E
    obtain ⟨q,rfl⟩ := E.surjective p
    have ht : (E q).val ∈ pslAxisTrace Gamma (axisToPSL Gamma l (r i)) ↔
        q.val ∈ OrbitSurface.projection l.group '' range (r i).axis := by
      rw [←axisToPSL_trace Gamma l (r i)]
      change quotientHomeomorph Gamma l q.val ∈ quotientHomeomorph Gamma l '' _ ↔ _
      constructor
      · rintro ⟨v,hv,hvEq⟩
        exact (quotientHomeomorph Gamma l).injective hvEq ▸ hv
      · intro hq
        exact ⟨_,hq,rfl⟩
    rw [ht,htrace i q]
    change ConnectedComponents.mk q=ConnectedComponents.mk (axisBoundaryPoint Gamma l C r hfr i) ↔
      e (ConnectedComponents.mk q)=e (ConnectedComponents.mk (axisBoundaryPoint Gamma l C r hfr i))
    exact e.injective.eq_iff.symm

end WP.V5.Local.CoreSL
