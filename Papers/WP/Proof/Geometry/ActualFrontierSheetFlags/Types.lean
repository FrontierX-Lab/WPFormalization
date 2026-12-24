import Papers.WP.Proof.Geometry.ActualPhysicalEdgeSides.ActualSides
import Papers.WP.Proof.Geometry.ActualNativeFaceMetric.GraphBoundary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.SheetFlags
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.V5.Stage1.NativeFaces

/-- The actual open rectangle around a physical edge point. -/
def fullBox (t r:ℝ) :Set (ℝ×ℝ):=Ioo (t-r) (t+r) ×ˢ Ioo (-r) r

theorem fullBox_open (t r:ℝ):IsOpen (fullBox t r):=isOpen_Ioo.prod isOpen_Ioo

theorem fullBox_center (t r:ℝ) (hr:0<r):(t,0)∈fullBox t r:=by
  constructor <;> constructor <;> linarith

theorem sideBox_subset_full (t r:ℝ) (b:Bool) :
    PhysicalSides.sideBox t r b⊆fullBox t r:=by
  intro p hp
  obtain ⟨hp1,hp2,_hn⟩:=PhysicalSides.sideBox_abs_and_nonzero t r b p hp
  exact ⟨by obtain ⟨h1,h2⟩:=abs_lt.mp hp1;constructor <;> linarith,
    abs_lt.mp hp2⟩

theorem fullBox_mono (t r R:ℝ) (h:r≤R):fullBox t r⊆fullBox t R:=by
  rintro p ⟨h1,h2⟩
  constructor <;> constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

theorem nonzero_fullBox_side (t r:ℝ) (p:ℝ×ℝ) (hp:p∈fullBox t r) (hn:p.2≠0):
    ∃b:Bool,p∈PhysicalSides.sideBox t r b:=by
  by_cases hpos:0<p.2
  · exact ⟨true,hp.1,hpos,hp.2.2⟩
  · exact ⟨false,hp.1,hp.2.1,lt_of_le_of_ne (le_of_not_gt hpos) hn⟩

variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface)) (s:Finset B.curves.Primitive)
  (z:ℍ) (hz:B.surface.project z∈carrier B s)
  (N:EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN:N.support=carrier B s) (hNon:2 ≤ s.card ∨ ∃gamma∈s,¬SimpleTrace B gamma)

/-- Actual plane faces, retaining their original component label. -/
abbrev PlaneFaces:Type u:={c:graphFaces B hc l s z hz N hN hNon //
  Nonempty ((graphFaceRegion B hc l s z hz N hN hNon c)≃ₜℂ)}

/-- A sheet is a genuine finite H2 frontier point of its actual chosen
plane-face section, with the face label and multiplicity both retained. -/
abbrev FrontierSheets
    (L:∀c:PlaneFaces B hc l s z hz N hN hNon,
      C(graphFaceRegion B hc l s z hz N hN hNon c.val,ℍ)) :Type u:=
  Σc:PlaneFaces B hc l s z hz N hN hNon,{x:ℍ //x∈frontier (range (L c))}

end WP.V5.Stage1.SheetFlags
