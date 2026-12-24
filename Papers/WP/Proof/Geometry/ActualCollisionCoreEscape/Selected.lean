import Papers.WP.Proof.Geometry.ActualCollisionCoreEscape.Partition
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Family
import Papers.WP.Proof.Geometry.ActualCoreInterior.Convex

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CollisionCoreEscape
open Set Metric WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.V5.Stage1.FirstExteriorArc
variable (Δ:Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

lemma actual_component_interior_nonempty (F:Finset (Classes.Primitive Δ))
    (C:ActualCutComponent Δ F) : (interior (componentClosure Δ F C)).Nonempty := by
  rw [componentClosure_interior]
  obtain ⟨z,hz,hC⟩:=C.property
  exact ⟨z,hC ▸ mem_cutComponent Δ F z hz⟩

/-- Any TRUE convex container of TWO DISTINCT selected closed cores has
an actual nonempty OPEN interior outside EVERY selected original core.
The full locally finite family is used, including all deck translates. -/
theorem actual_two_core_open_escape (F:Finset (Classes.Primitive Δ))
    (hs:∀c∈F,InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    {k:ℕ} (z:Fin k→ℍ) (C D:selectedComponents Δ F z) (hCD:C≠D)
    (hp:Pairwise (fun E H:selectedComponents Δ F z=>
      Disjoint (componentClosure Δ F E.val) (componentClosure Δ F H.val)))
    (K:Set ℍ) (hK:GeodesicallyConvex K)
    (hC:componentClosure Δ F C.val⊆K) (hD:componentClosure Δ F D.val⊆K) :
    let O:=interior K∩(⋃E:selectedComponents Δ F z,componentClosure Δ F E.val)ᶜ
    IsOpen O ∧ O.Nonempty := by
  let A:selectedComponents Δ F z→Set ℍ:=fun E=>componentClosure Δ F E.val
  have hLF:LocallyFinite A:=selected_component_closures_locallyFinite Δ F z hs hd
  have hClosed:∀E,IsClosed (A E):=fun E=>componentClosure_closed Δ F E.val
  have hO:IsOpen (interior K∩(⋃E,A E)ᶜ):=
    isOpen_interior.inter (hLF.isClosed_iUnion hClosed).isOpen_compl
  refine ⟨hO,?_⟩
  by_contra hn
  have hcover:interior K⊆⋃E,A E := by
    intro x hx
    by_contra hxA
    exact hn ⟨x,hx,hxA⟩
  obtain ⟨c,hc⟩:=actual_component_interior_nonempty Δ F C.val
  have hcK:c∈interior K:=interior_mono hC hc
  have hmono:interior K⊆A C:=preconnected_closed_partition A hClosed hLF hp
    (interior K) (CoreInterior.geodesic_convex_interior_preconnected K hK) hcover C
    ⟨c,hcK,interior_subset hc⟩
  obtain ⟨d,hdD⟩:=actual_component_interior_nonempty Δ F D.val
  have hdK:d∈interior K:=interior_mono hD hdD
  exact Set.disjoint_left.mp (hp hCD) (hmono hdK) (interior_subset hdD)

end WP.V5.Stage1.CollisionCoreEscape
