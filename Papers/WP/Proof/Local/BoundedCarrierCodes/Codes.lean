import Papers.WP.Proof.Local.BoundedCarrierCodes.Catalogues

/-! Actual open complement components give a finite T-free rooted code.
The true finite-cut factory supplies component finiteness; no weak orbit
tags or asserted realization are used. -/
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.BoundedCodes
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.CarrierRootedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
local instance codeDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance codeFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) (W:ℝ)

def BoundedRootedCode := ΣF:ShortCatalogue B W,
  ConnectedComponents (sourceComplement B hc l (nativeEdges B hc l F.val))

include beta in
theorem shortComponentFinite (F:ShortCatalogue B W) :
    Finite (ConnectedComponents (sourceComplement B hc l (nativeEdges B hc l F.val))) := by
  let e:=sourceComponentIndex B hc l (nativeEdges B hc l F.val)
    (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1)
    (nativeEdges_disjoint B hc l F.val F.property.2.2) beta
  exact Finite.of_injective e e.injective

include beta in
theorem boundedRootedCodeFinite : Finite (BoundedRootedCode B hc l W) := by
  letI : ∀F:ShortCatalogue B W,
      Finite (ConnectedComponents (sourceComplement B hc l (nativeEdges B hc l F.val))):=
    shortComponentFinite B hc l beta W
  exact inferInstanceAs (Finite (Sigma _))

@[instance_reducible] def boundedRootedCodeFintype : Fintype (BoundedRootedCode B hc l W):=by
  letI:=boundedRootedCodeFinite B hc l beta W
  exact Fintype.ofFinite _

def rawCode (q:BoundedRootedCode B hc l W) : RootedCutCode B hc l:=⟨q.1.val,q.2⟩

theorem rawCode_injective : Function.Injective (rawCode B hc l W) := by
  rintro ⟨⟨F,hF⟩,q⟩ ⟨⟨K,hK⟩,s⟩ he
  have hFK:F=K:=congrArg Sigma.fst he
  subst K
  have hqs:q=s:=eq_of_heq (Sigma.mk.inj_iff.mp he).2
  subst s
  rfl

end WP.V5.BoundedCodes
