import Papers.WP.Proof.Local.FunnelMover.Frontier

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Local.FunnelMover
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FunnelConfinement
open WP.Geometry.HyperbolicModel.ConvexDomain

/-- Failure of every actual component mover forces the WHOLE tuple to
preserve the SAME genuine wall exterior, not separately conjugate walls. -/
theorem tuple_preserves_exterior_of_no_mover (C : Set UpperHalfPlane) {j : ℕ}
    (a : Fin j → PSL2) (hC : ∀ i, a i • C=C)
    (o : UpperHalfPlane) (ho : o ∈ interior C) (b : BoundaryWall C)
    (x : UpperHalfPlane) (hx : x∈Cᶜ)
    (hComp : connectedComponentIn Cᶜ x=wallOutside C o ho b)
    (hNo : ∀ i, connectedComponentIn Cᶜ x=connectedComponentIn Cᶜ (a i • x)) :
    ∀ i, a i • wallOutside C o ho b=wallOutside C o ho b := by
  intro i
  have hImage : (fun z : UpperHalfPlane => a i • z) '' C=C := hC i
  have hCompl := (Homeomorph.smul (a i)).image_compl C
  change (fun z : UpperHalfPlane => a i • z) '' Cᶜ=((fun z : UpperHalfPlane => a i • z) '' C)ᶜ at hCompl
  rw [hImage] at hCompl
  have he := (Homeomorph.smul (a i)).image_connectedComponentIn hx
  change (fun z : UpperHalfPlane => a i • z) '' connectedComponentIn Cᶜ x=
    connectedComponentIn ((fun z : UpperHalfPlane => a i • z) '' Cᶜ) (a i • x) at he
  rw [hCompl,←hNo i,hComp] at he
  exact he

end WP.V5.Local.FunnelMover
