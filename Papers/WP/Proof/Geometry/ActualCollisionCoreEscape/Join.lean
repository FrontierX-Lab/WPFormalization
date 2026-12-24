import Papers.WP.Proof.Geometry.ActualCollisionCoreEscape.Selected
import Papers.WP.Proof.Local.CoreCover.CoreHull

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CollisionCoreEscape
open Set WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.FirstExteriorArc WP.V5.Local
variable (Δ:Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The SAME actual two-cut dictionary and subgroup join produce a genuine
open escape. hCcore/hDcore are the precise normal finite-area cut/Nielsen
identifications already proved for actual cofinite cuts; no topology/count
result is assumed. Their actual source instantiation is kept explicit. -/
theorem actual_join_core_open_escape (F:Finset (Classes.Primitive Δ))
    (hs:∀c∈F,InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    {k:ℕ} (z:Fin k→ℍ) (C D:selectedComponents Δ F z) (hCD:C≠D)
    (hp:Pairwise (fun E H:selectedComponents Δ F z=>
      Disjoint (componentClosure Δ F E.val) (componentClosure Δ F H.val)))
    (H0 H1:Subgroup PSL2)
    (hCcore:componentClosure Δ F C.val=CoreCover.coreDomain H0)
    (hDcore:componentClosure Δ F D.val=CoreCover.coreDomain H1) :
    let O:=interior (CoreCover.coreDomain (H0⊔H1))∩
      (⋃E:selectedComponents Δ F z,componentClosure Δ F E.val)ᶜ
    IsOpen O ∧ O.Nonempty := by
  apply actual_two_core_open_escape Δ F hs hd z C D hCD hp _ (CoreCover.coreDomain_convex _)
  · rw [hCcore]
    exact CoreCover.coreDomain_mono le_sup_left
  · rw [hDcore]
    exact CoreCover.coreDomain_mono le_sup_right

end WP.V5.Stage1.CollisionCoreEscape
