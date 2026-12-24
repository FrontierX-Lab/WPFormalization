import Papers.WP.Proof.Local.CarrierRootedCut.Injection

/-! Finite genuine short physical boundary catalogues. No count estimate,
statistical conclusion, native realization or completeness is a field. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.BoundedCodes
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

/-- Actual simple/disjoint finite primitive catalogues inside the original
finite short-geodesic catalogue. Repeated ambient boundary images are already
deduplicated, while formal slot multiplicities are not changed anywhere. -/
def ShortCatalogue (B:BorderedGeometry.{u,v}) (W:ℝ) :=
  {F:Finset B.curves.Primitive // F⊆B.curves.short W ∧
    (∀c∈F,SimpleTrace B c) ∧
    (∀c∈F,∀d∈F,c≠d→Disjoint (B.curves.trace c) (B.curves.trace d))}

instance shortCatalogueFinite (B:BorderedGeometry.{u,v}) (W:ℝ) :
    Finite (ShortCatalogue B W) := by
  let f:ShortCatalogue B W→↥((B.curves.short W).powerset):=
    fun F=>⟨F.val,Finset.mem_powerset.mpr F.property.1⟩
  apply Finite.of_injective f
  intro F K h
  exact Subtype.ext (congrArg (fun t:↥((B.curves.short W).powerset)=>t.val) h)

instance shortCatalogueFintype (B:BorderedGeometry.{u,v}) (W:ℝ) :
    Fintype (ShortCatalogue B W):=Fintype.ofFinite _

theorem shortCatalogue_card_le (B:BorderedGeometry.{u,v}) (W:ℝ) :
    Fintype.card (ShortCatalogue B W)≤2^(B.curves.short W).card := by
  let f:ShortCatalogue B W→↥((B.curves.short W).powerset):=
    fun F=>⟨F.val,Finset.mem_powerset.mpr F.property.1⟩
  have hi:Function.Injective f:=fun _ _ h=>Subtype.ext (congrArg (fun t:↥((B.curves.short W).powerset)=>t.val) h)
  simpa only [Fintype.card_coe,Finset.card_powerset] using Fintype.card_le_of_injective f hi

end WP.V5.BoundedCodes
