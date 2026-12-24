import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBendStable

/-! Change of marking for the pure word tests, including cyclic orientation. -/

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

open WP.V5.Local.WPSource
variable (M : GeometricMarkingGroup P) (φ : M.geometricAut)

theorem marked_root (i : Fin n) (u : MappingClass P M) :
    ∃ ψ : M.geometricAut, mappingClassOf P M ψ = u ∧ ψ.val (P.generator i) = P.generator i := by
  let _ := M.inner_normal
  have hs : Function.Surjective (mappingClassOf P M) := QuotientGroup.mk'_surjective M.inner
  obtain ⟨ψ,rfl⟩ := hs u
  obtain ⟨d,hd⟩ := ((M.geometric_mem _).mp ψ.property).1 i
  let c : M.geometricAut := ⟨MulAut.conj d⁻¹,M.all_inner _⟩
  have hh : mappingClassOf P M c = 1 :=
    (QuotientGroup.eq_one_iff c).mpr ((M.inner_mem c).mpr ⟨_,rfl⟩)
  refine ⟨c * ψ,by rw [map_mul,hh,one_mul],?_⟩
  change d⁻¹ * ψ.val (P.generator i) * (d⁻¹)⁻¹ = _
  rw [hd]
  group

theorem labelled_map (h : labelled P a) : labelled P (φ.val a) := by
  obtain ⟨i,u,h⟩ := h
  obtain ⟨d,hd⟩ := ((M.geometric_mem _).mp φ.property).1 i
  refine ⟨i,φ.val u * d,?_⟩
  rcases h with rfl|rfl
  · left
    simp only [map_mul,map_inv,hd,mul_inv_rev,mul_assoc]
  right
  simp only [map_mul,map_inv,hd,mul_inv_rev,inv_inv,mul_assoc]

theorem labelled_map_iff : labelled P (φ.val a) ↔ labelled P a := by
  refine ⟨fun h => ?_,labelled_map M φ⟩
  exact (φ.val.symm_apply_apply a) ▸
    (show labelled P (φ.val.symm (φ.val a)) from labelled_map M φ⁻¹ h)

theorem apart_map (a b : Deck R.val) : apart (φ.val a) (φ.val b) ↔ apart a b := by
  simp only [apart,← map_inv,ne_eq,EmbeddingLike.apply_eq_iff_eq]

theorem returns_map (a b : Deck R.val) : returns (φ.val a) (φ.val b) ↔ returns a b := by
  unfold returns
  rw [φ.val.surjective.exists]
  simp only [← map_inv,← map_mul,apart_map]

variable (τ : BorderedWP.MarkedRepresentation P L)
    (he : ∀ d, ρ.val.hom (φ.val d) = τ.val.hom d)

include he in
theorem value_map (a b c : Deck R.val) :
    value (φ.val a) (φ.val b) (φ.val c) (BorderedWP.toMarkedClass ρ) =
      value a b c (BorderedWP.toMarkedClass τ) := by
  change read (ρ.val.hom _) (ρ.val.hom _) (ρ.val.hom _) =
    read (τ.val.hom _) (τ.val.hom _) (τ.val.hom _)
  rw [he,he,he]

include he in
theorem passing_map (a b : Deck R.val) :
    passing (φ.val a) (φ.val b) (BorderedWP.toMarkedClass ρ) ↔
      passing a b (BorderedWP.toMarkedClass τ) := by
  unfold passing
  rw [φ.val.surjective.forall]
  simp only [← map_inv,← map_mul,apart_map,value_map ρ M φ τ he]

include he in
theorem near_map (a b : Deck R.val) :
    Near (φ.val a) (φ.val b) (BorderedWP.toMarkedClass ρ) ↔
      Near a b (BorderedWP.toMarkedClass τ) := by
  unfold Near
  rw [φ.val.surjective.exists]
  simp only [← map_inv,← map_mul,apart_map,returns_map,passing_map ρ M φ τ he,labelled_map_iff]

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
