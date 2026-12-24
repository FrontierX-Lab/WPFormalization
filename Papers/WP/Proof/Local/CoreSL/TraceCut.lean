import Papers.WP.Proof.Geometry.CoherentSL.Primitive
import Papers.WP.Proof.Geometry.ActualFiniteCutComponents

/-! Literal finite closed-geodesic cuts transported to the SAME given
coherent lift. No new lift is selected and no peripheral sign is changed. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreSL
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge

/-- Image of the original complete primitive catalog's ACTUAL finite cut. -/
def cutClasses (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (F : Finset C.Primitive) :
    Finset (Classes.Primitive l.group) := F.map (primitiveEquiv S hc C l).toEmbedding

lemma trace_mem_iff (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (c : C.Primitive) (z : ℍ) :
    let := source_lift_discrete S l
    let := source_lift_free S l
    OrbitSurface.projection l.group z ∈ Classes.trace l.group (primitiveEquiv S hc C l c) ↔
      S.project z ∈ C.trace c := by
  dsimp only
  let := source_lift_discrete S l
  let := source_lift_free S l
  rw [←primitiveEquiv_trace S hc C l c,←sourceIsometry_projection S hc l z]
  constructor
  · intro hz
    exact ⟨_,hz,rfl⟩
  · rintro ⟨q,hq,he⟩
    exact (sourceIsometry S hc l).injective he ▸ hq

/-- The actual upstairs cut is IDENTICAL as a subset of H2; matching lengths
alone would not imply this statement. -/
lemma upstairsCut_eq (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (F : Finset C.Primitive) :
    let := source_lift_discrete S l
    let := source_lift_free S l
    FiniteCut.upstairsCut l.group (cutClasses S hc C l F) =
      S.project ⁻¹' (⋃ c ∈ F, C.trace c) := by
  dsimp only
  let := source_lift_discrete S l
  let := source_lift_free S l
  ext z
  change (∃ c ∈ cutClasses S hc C l F, OrbitSurface.projection l.group z ∈ Classes.trace l.group c) ↔ _
  constructor
  · rintro ⟨c,hcF,hz⟩
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hcF
    exact mem_iUnion₂.mpr ⟨d,hd,(trace_mem_iff S hc C l d z).mp hz⟩
  · intro hz
    obtain ⟨d,hd,hz⟩ := mem_iUnion₂.mp hz
    exact ⟨primitiveEquiv S hc C l d,Finset.mem_map.mpr ⟨d,hd,rfl⟩,
      (trace_mem_iff S hc C l d z).mpr hz⟩

lemma cutOpen_eq (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (C : PrimitiveGeometry.{u,v} S) (l : SL2Lift (sourceDeck S)) (F : Finset C.Primitive) :
    let := source_lift_discrete S l
    let := source_lift_free S l
    FiniteCut.cutOpen l.group (cutClasses S hc C l F) =
      (S.project ⁻¹' (⋃ c ∈ F, C.trace c))ᶜ := by
  dsimp only
  let := source_lift_discrete S l
  let := source_lift_free S l
  exact congrArg compl (upstairsCut_eq S hc C l F)

end WP.V5.Local.CoreSL
