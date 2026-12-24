import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPairLift

/-! Actual stabilizers are the based deck automorphisms fixing both signed words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut


open WP.V5.Local.FullWordCut

namespace OrderTrace

variable {g : ℕ} {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)

variable (o : ℍ) (ho : o ∈ interior (coreDomain (Deck (BorderedWP.markedImage ρ))))

variable {a b c : Deck R.val}

variable {A B : BoundaryWall (coreDomain (Deck (BorderedWP.markedImage ρ)))}

open WP.V5.Local.WPSource BasedPair
variable (M : GeometricMarkingGroup P)
local notation "π" => mappingClassOf P M

def fixesHom (a b : Deck R.val) :
    fixes M a b →* MulAction.stabilizer (MappingClass P M) (label a b) :=
  ((π).comp (fixes M a b).subtype).codRestrict _ fun φ => by
    rw [← fixes_map M]
    exact ⟨φ.val,φ.property,rfl⟩

def stabilizerIso (h : Rigid a b) :
    fixes M a b ≃* MulAction.stabilizer (MappingClass P M) (label a b) :=
  MulEquiv.ofBijective (fixesHom M a b) (by
    constructor
    · intro φ ψ e
      exact Subtype.ext (based_eq M h (congrArg Subtype.val e)
        (φ.property.1.trans ψ.property.1.symm) (φ.property.2.trans ψ.property.2.symm))
    intro u
    obtain ⟨φ,hφ,h₁,h₂⟩ := lift_pair M (MulAction.mem_stabilizer_iff.mp u.property)
    exact ⟨⟨φ,h₁,h₂⟩,Subtype.ext hφ⟩)

theorem rigid_pair {u v : Deck R.val} (hr : Rigid a b)
    (he : label a b = label u v) : Rigid u v := by
  obtain ⟨d,rfl,rfl⟩ := label_eq.mp he
  intro z hz hz'
  have hh (w : Deck R.val) (h : z * (d * w * d⁻¹) * z⁻¹ = d * w * d⁻¹) :
      d⁻¹ * z * d * w * (d⁻¹ * z * d)⁻¹ = w := by
    rw [show d⁻¹ * z * d * w * (d⁻¹ * z * d)⁻¹ =
      d⁻¹ * (z * (d * w * d⁻¹) * z⁻¹) * d by group,h]
    group
  have hf := hr _ (hh _ hz) (hh _ hz')
  rw [show z = d * (d⁻¹ * z * d) * d⁻¹ by group,hf]
  group

end OrderTrace

open BasedPair
namespace MarkedGaps
variable {ρ l hL i} (D : MarkedGaps ρ l hL i)
local notation "W" => cuffWall ρ i (hL i)
local notation "V" => Label (Deck R.val)



open OrderTrace

local notation "Rep" => representatives hG D.base D.interior W (L i)

open WP.V5.Local.WPSource
variable (M : GeometricMarkingGroup P)

theorem edge_rigid (e : D.Edge) {a b : Deck R.val}
    (he : D.edgeCode e = BasedPair.label a b) : Rigid a b := by
  obtain ⟨⟨u,v,h,hu,hv⟩,_⟩ := D.edge_axis e
  exact rigid_pair (rigid_edge ρ l D.base D.interior
    (awake.ne hG D.base D.interior W e.val.val) hu hv) (h.trans he)

theorem bend_rigid (e : D.Bend) {a b : Deck R.val}
    (he : D.bendCode e = BasedPair.label a b) : Rigid a b := by
  obtain ⟨⟨u,v,h,hu,hv⟩,_⟩ := D.bend_axis e
  exact rigid_pair (rigid_bend ρ l D.base D.interior
    (awake.ne hG D.base D.interior W e.val.val) hu hv) (h.trans he)
end MarkedGaps

end WP.Geometry.HyperbolicGaps.Normal
