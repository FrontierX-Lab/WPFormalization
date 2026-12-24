import Papers.WP.Proof.Topology.ActualOppositePairFibers

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology Pointwise
open Set Metric _root_.Topology Relation

namespace WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing

open PrimitiveAxisBridge ConvexDomain GlobalFactory IntrinsicBoundary RegionCompletion
open MarkedCut
open WP.External WP.External.ShortFillingGeometry WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {k n : ℕ} (κ : Fin k → Classes.Primitive Δ) (hi : Function.Injective κ)
variable (hs : ∀ e, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
  (Ico 0 (Classes.length Δ (κ e))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "α" => componentIndex Δ F hf hS hD
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "v" a:max => Equiv.symm α a
local notation "z" a:max => GlobalFactory.lift Δ F (Equiv.symm α a)
local notation "Γ" a:max => groupAt Δ F (Equiv.symm α a)
local notation "C" a:max => pieceDomain Δ F (GlobalFactory.lift Δ F (Equiv.symm α a))
local notation "B" a:max => bordered Δ F hf hS hD (Equiv.symm α a)
local notation "P" a:max => pieceAt Δ κ hi hs hd hf β a
local notation "SΔ" => CompleteFiniteType.completeBorderedGeometry Δ hf

theorem ambientPoint_continuous : Continuous (ambientPoint Δ κ hi hs hd hf β) :=
  continuous_sigma fun a => closedPieceAmbientMap_continuous Δ F (z a)

/-- Finite sums of these actual proper maps are closed; whole pieces need not be compact. -/
theorem ambientPoint_closed : IsClosedMap (ambientPoint Δ κ hi hs hd hf β) := by
  intro A hA
  have hslice := isClosed_sigma_iff.mp hA
  have himage : ambientPoint Δ κ hi hs hd hf β '' A =
      ⋃ a : Fin (D).components, (P a).point ''
        ((fun q : (P a).model.surface.Point => (⟨a, q⟩ : Pieces Δ κ hi hs hd hf β)) ⁻¹' A) := by
    ext p
    constructor
    · rintro ⟨⟨a, q⟩, hq, rfl⟩
      exact mem_iUnion.mpr ⟨a, q, hq, rfl⟩
    · intro hp
      obtain ⟨a, q, hq, he⟩ := mem_iUnion.mp hp
      exact ⟨⟨a, q⟩, hq, he⟩
  rw [himage]
  exact isClosed_iUnion_of_finite fun a =>
    (ambient_proper Δ F (z a) (lift_mem Δ F _) hS hD).isClosedMap _ (hslice a)

theorem ambientPoint_surjective : Function.Surjective (ambientPoint Δ κ hi hs hd hf β) := by
  intro p
  obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective Δ p
  obtain ⟨a, ha⟩ := componentSupport_cover Δ κ hi hs hd hf β x
  change OrbitSurface.projection Δ x ∈ closure (ambientComponentImage Δ F (z a)) at ha
  rw [closure_ambientComponentImage Δ F (z a) (lift_mem Δ F _) hS hD] at ha
  obtain ⟨y, hy, he⟩ := ha
  refine ⟨⟨a, restrictedProjection (Γ a) (C a) ⟨y, hy⟩⟩, ?_⟩
  change OrbitSurface.projection Δ y = OrbitSurface.projection Δ x
  exact he

theorem ambientPoint_quotient : IsQuotientMap (ambientPoint Δ κ hi hs hd hf β) :=
  (ambientPoint_closed Δ κ hi hs hd hf β).isQuotientMap
    (ambientPoint_continuous Δ κ hi hs hd hf β) (ambientPoint_surjective Δ κ hi hs hd hf β)

/-- The topology is the quotient by literal opposite pairs, on the original whole pieces. -/
abbrev Reglued := Quotient (pairingSetoid Δ κ hi hs hd hf β)

def regluingHomeomorph : Reglued Δ κ hi hs hd hf β ≃ₜ (SΔ).surface.Point :=
  (Homeomorph.Quotient.congrRight (r := pairingSetoid Δ κ hi hs hd hf β)
    (r' := Setoid.ker (ambientPoint Δ κ hi hs hd hf β))
      (fun x y => (ambient_fiber_iff Δ κ hi hs hd hf β x y).symm)).trans
        (Topology.IsQuotientMap.homeomorph
          (f := ⟨ambientPoint Δ κ hi hs hd hf β, ambientPoint_continuous Δ κ hi hs hd hf β⟩)
          (ambientPoint_quotient Δ κ hi hs hd hf β))

theorem regluingHomeomorph_mk (q : Pieces Δ κ hi hs hd hf β) :
    regluingHomeomorph Δ κ hi hs hd hf β
      (Quotient.mk (pairingSetoid Δ κ hi hs hd hf β) q) = ambientPoint Δ κ hi hs hd hf β q := rfl

theorem regluing_piece (a : Fin (D).components) (q : (P a).model.surface.Point) :
    regluingHomeomorph Δ κ hi hs hd hf β
      (Quotient.mk (pairingSetoid Δ κ hi hs hd hf β) ⟨a, q⟩) = (P a).point q := rfl

theorem regluing_project (a : Fin (D).components) (x : C a) :
    regluingHomeomorph Δ κ hi hs hd hf β (Quotient.mk (pairingSetoid Δ κ hi hs hd hf β)
      ⟨a, restrictedProjection (Γ a) (C a) x⟩) = OrbitSurface.projection Δ x.val := rfl

theorem quotient_side_pair (e : Fin k) (t : AddCircle (Classes.length Δ (κ e))) :
    Quotient.mk (pairingSetoid Δ κ hi hs hd hf β) (side Δ κ hi hs hd hf β e 0 t) =
      Quotient.mk (pairingSetoid Δ κ hi hs hd hf β) (side Δ κ hi hs hd hf β e 1 t) :=
  Quotient.sound (EqvGen.rel _ _ ⟨e, t, rfl, rfl⟩)

theorem regluing_side_real (e : Fin k) (j : Fin 2) (t : ℝ) :
    regluingHomeomorph Δ κ hi hs hd hf β (Quotient.mk (pairingSetoid Δ κ hi hs hd hf β)
      (side Δ κ hi hs hd hf β e j t)) =
        OrbitSurface.projection Δ ((Classes.representative Δ (κ e)).axis t) :=
  side_ambient_real Δ κ hi hs hd hf β e j t

theorem empty_pairing_eq (hk : k = 0) (x y : Pieces Δ κ hi hs hd hf β) :
    EqvGen (PairStep Δ κ hi hs hd hf β) x y ↔ x = y := by
  constructor
  · intro h
    induction h with
    | rel u w huw =>
      obtain ⟨e, _⟩ := huw
      exact Fin.elim0 (hk ▸ e)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hab hbc => exact hab.trans hbc
  · rintro rfl
    exact EqvGen.refl _

theorem empty_ambient_fiber (hk : k = 0) (x y : Pieces Δ κ hi hs hd hf β) :
    ambientPoint Δ κ hi hs hd hf β x = ambientPoint Δ κ hi hs hd hf β y ↔ x = y :=
  (ambient_fiber_iff Δ κ hi hs hd hf β x y).trans
    (empty_pairing_eq Δ κ hi hs hd hf β hk x y)

end WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
