import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBundle

/-! Split the arclength sum into exterior triples and the remaining directed returns. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)
open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.GenuineChildCut
open scoped ENNReal

def bundled (R : exits hG o ho i x → Bool → representatives hG o ho i x)
    (z : exits hG o ho i x × Option Bool) : representatives hG o ho i x :=
  z.2.elim z.1.val (R z.1)

abbrev residual (R : exits hG o ho i x → Bool → representatives hG o ho i x) :=
  ↥((range (bundled hG o ho i R))ᶜ : Set (representatives hG o ho i x))

include hc hv hb hx in
theorem bundled_injective (hN : nonpants G o ho i x)
    (hp : ∀ j : BoundaryWall U, ∃ y, period o ho j G y)
    (R : exits hG o ho i x → Bool → representatives hG o ho i x)
    (hR : ∀ j b, incident hG o ho i j b (R j b)) :
    Function.Injective (bundled hG o ho i R) := by
  rintro ⟨j, _|a⟩ ⟨k, _|b⟩ h
  · exact Prod.ext (Subtype.ext h) rfl
  · change j.val = R k b at h
    exact False.elim (j.property (h.symm ▸ (hR k b).1))
  · change R j a = k.val at h
    exact False.elim (k.property (h ▸ (hR j a).1))
  change R j a = R k b at h
  have ht : incident hG o ho i j a (R k b) := h ▸ hR j a
  obtain ⟨rfl, rfl⟩ := incidence_unique hG o ho i hc hv hb hx hN hp ht (hR k b)
  rfl

theorem group_triples {T S : Type} (B : T × Option Bool → S)
    (hB : Function.Injective B) (f : S → ℝ≥0∞) :
    (∑' j : T, (f (B (j, none)) + f (B (j, some true)) + f (B (j, some false)))) +
      (∑' j : ↥((range B)ᶜ : Set S), f j.val) = ∑' j, f j := by
  have hs := ENNReal.summable.tsum_add_tsum_compl (f := f) (s := range B) ENNReal.summable
  refine Eq.trans ?_ hs
  congr 1
  rw [← (Equiv.ofInjective B hB).tsum_eq (fun k => f k.val), ENNReal.tsum_prod']
  apply tsum_congr
  intro j
  rw [tsum_fintype, Fintype.sum_option, Fintype.sum_bool, ← add_assoc]
  rfl

end WP.Geometry.HyperbolicGaps.Normal
